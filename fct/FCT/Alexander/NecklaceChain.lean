module

public import FCT.Alexander.Necklace
public import FCT.Alexander.BoxTrace

/-!
# Systems of arcs in which every end is shared by two arcs are disjoint simple polygons

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10). At
the level of `p`, the necklaces of the excised sphere are made of two kinds of arcs: the petal arcs
outside the box and the edges of the middle square of the box boundary that lie in the wall `D₁`.
At every crossing point of a petal with the middle square exactly one petal arc and one wall edge
end; at the other vertices of the middle square either no wall edge or two of them end. This file
turns such a system of arcs into finitely many pairwise disjoint simple polygons (W3 brief §43b,
"the pairing").

* **Simple paths** (`IsSimplePath.reverse`, **`IsSimplePath.join`**): reversing a simple path,
  and joining two simple paths at a common end where they meet only, give simple paths.
* **Arc systems** (`arcPath`, **`exists_simplePolygons_of_arcs`**): a finite set of simple paths
  `x, m, y`, two of them meeting only in common ends, in which every end is an end of exactly two
  of the paths, is the union of finitely many pairwise disjoint simple polygons. Proof: strong
  induction on the number of arcs; two arcs with a common end are joined into one arc
  (`IsSimplePath.join`), or close up to a simple polygon when they have both ends in common
  (`IsSimplePolygon.of_join`).
* **Wall edges and crossing arcs of a polygon** (**`exists_simplePolygons_of_edges`**): for a
  simple polygon `g`, a set `F` of its edges and finitely many simple paths between vertices of `g`
  meeting `g` only in their ends and pairwise disjoint, if at each vertex of `g` exactly one of its
  two edges is in `F` when the vertex is an end of one of the paths and none or both otherwise,
  then the edges of `F` and the paths make up finitely many pairwise disjoint simple polygons.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

section ArcSystem

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A segment inside the pair of its ends is degenerate. -/
theorem eq_of_segment_subset_pair {x y : E} (h : segment ℝ x y ⊆ {x, y}) : x = y := by
  rcases h (midpoint_mem_segment x y) with h' | h'
  · exact (midpoint_eq_left_iff ℝ).1 h'
  · exact (midpoint_eq_right_iff ℝ).1 (mem_singleton_iff.1 h')

/-- A reversed simple path is simple. -/
theorem IsSimplePath.reverse {l : List E} (h : IsSimplePath l) : IsSimplePath l.reverse := by
  refine ⟨List.nodup_reverse.2 h.1, fun e he f hf hef => ?_⟩
  rw [pathEdges_reverse, List.mem_map] at he hf
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨f', hf', rfl⟩ := hf
  rw [List.mem_reverse] at he' hf'
  have hne : e' ≠ f' := fun h => hef (h ▸ rfl)
  have := h.2 e' he' f' hf' hne
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [segment_symm ℝ e'.2, segment_symm ℝ f'.2, pair_comm e'.2, pair_comm f'.2]
  exact this

/-- **Two simple paths meeting only in a common end join up to a simple path.** -/
theorem IsSimplePath.join {x y z : E} {A B : List E} (hA : IsSimplePath (x :: (A ++ [y])))
    (hB : IsSimplePath (y :: (B ++ [z])))
    (hmeet : pathSet (x :: (A ++ [y])) ∩ pathSet (y :: (B ++ [z])) ⊆ {y}) :
    IsSimplePath (x :: (A ++ y :: (B ++ [z]))) := by
  have hsplit : x :: (A ++ y :: (B ++ [z])) = (x :: A) ++ y :: (B ++ [z]) := by simp
  have hAx : x :: (A ++ [y]) = (x :: A) ++ [y] := by simp
  have hedges : pathEdges (x :: (A ++ y :: (B ++ [z]))) =
      pathEdges (x :: (A ++ [y])) ++ pathEdges (y :: (B ++ [z])) := by
    rw [hsplit, pathEdges_append_cons, hAx]
  have hyA : ∀ e ∈ pathEdges (x :: (A ++ [y])), y ∈ segment ℝ e.1 e.2 → y = e.1 ∨ y = e.2 :=
    fun e he hye => by
      rw [hAx] at hA he
      exact hA.last_mem (by simp) he hye
  have hyB : ∀ e ∈ pathEdges (y :: (B ++ [z])), y ∈ segment ℝ e.1 e.2 → y = e.1 ∨ y = e.2 :=
    fun e he hye => hB.head_mem (by simp) he hye
  have cross : ∀ e ∈ pathEdges (x :: (A ++ [y])), ∀ f ∈ pathEdges (y :: (B ++ [z])),
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    intro e he f hf w ⟨hwe, hwf⟩
    have hw : w = y := hmeet ⟨segment_subset_pathSet he hwe, segment_subset_pathSet hf hwf⟩
    subst hw
    exact ⟨hyA e he hwe, hyB f hf hwf⟩
  have hA1 : ((x :: A) ++ [y]).Nodup := hAx ▸ hA.1
  refine ⟨?_, fun e he f hf hef => ?_⟩
  · rw [hsplit, List.nodup_append]
    refine ⟨hA1.sublist (List.sublist_append_left _ _), hB.1, fun a ha b hb hab => ?_⟩
    subst hab
    have hay : a = y := hmeet ⟨mem_pathSet_of_mem (hAx ▸ List.mem_append_left [y] ha),
      mem_pathSet_of_mem hb⟩
    subst hay
    exact (List.nodup_append.1 hA1).2.2 a ha a (List.mem_singleton_self _) rfl
  · rw [hedges, List.mem_append] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hA.2 e he f hf hef
    · exact cross e he f hf
    · rw [inter_comm, inter_comm {e.1, e.2}]; exact cross f hf e he
    · exact hB.2 e he f hf hef

/-- The path of an arc `(x, m, y)`: from `x` through `m` to `y`. -/
def arcPath (a : E × List E × E) : List E :=
  a.1 :: (a.2.1 ++ [a.2.2])

omit [AddCommGroup E] [Module ℝ E] in
theorem arcPath_mk (x : E) (m : List E) (y : E) : arcPath (x, m, y) = x :: (m ++ [y]) := rfl

/-- **An arc system is a disjoint union of simple polygons.** A finite set of simple paths
`x, m, y`, two of them meeting only in common ends, in which every end of one of the paths is an
end of exactly one other path, is the union of finitely many pairwise disjoint simple polygons. -/
theorem exists_simplePolygons_of_arcs [DecidableEq E] (𝓐 : Finset (E × List E × E))
    (hs : ∀ a ∈ 𝓐, IsSimplePath (arcPath a))
    (hI : ∀ a ∈ 𝓐, ∀ b ∈ 𝓐, a ≠ b →
      pathSet (arcPath a) ∩ pathSet (arcPath b) ⊆ ({a.1, a.2.2} : Set E) ∩ {b.1, b.2.2})
    (hdeg : ∀ a ∈ 𝓐, ∀ z ∈ ({a.1, a.2.2} : Set E), ∃ b ∈ 𝓐, b ≠ a ∧
      z ∈ ({b.1, b.2.2} : Set E) ∧ ∀ c ∈ 𝓐, z ∈ ({c.1, c.2.2} : Set E) → c = a ∨ c = b) :
    ∃ N : Finset (List E), (∀ l ∈ N, IsSimplePolygon l) ∧
      (∀ l ∈ N, ∀ l' ∈ N, l ≠ l' → Disjoint (polygonSet l) (polygonSet l')) ∧
      ⋃ l ∈ N, polygonSet l = ⋃ a ∈ 𝓐, pathSet (arcPath a) := by
  obtain ⟨n, hn⟩ : ∃ n, 𝓐.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing 𝓐 with
  | _ n ih =>
  rcases 𝓐.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, by simp, by simp, by simp⟩
  -- two arcs sharing an end are the only arcs at that end
  have two : ∀ a ∈ 𝓐, ∀ b ∈ 𝓐, a ≠ b → ∀ z, z ∈ ({a.1, a.2.2} : Set E) →
      z ∈ ({b.1, b.2.2} : Set E) → ∀ c ∈ 𝓐, z ∈ ({c.1, c.2.2} : Set E) → c = a ∨ c = b := by
    intro a ha b hb hab z hza hzb c hc hzc
    obtain ⟨b₀, -, -, -, huniq⟩ := hdeg a ha z hza
    rcases huniq b hb hzb with h | h
    · exact absurd h.symm hab
    · subst h; exact huniq c hc hzc
  obtain ⟨x, m, y⟩ := a
  have hxy : x ≠ y := by
    have := (hs _ ha).1
    rw [arcPath_mk, List.nodup_cons] at this
    exact fun h => this.1 (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨b, hb, hba, hyb, -⟩ := hdeg _ ha y (by simp)
  -- the arc `b`, oriented from `y`
  obtain ⟨m', w, hbP, hbS, hbE⟩ : ∃ m' w, IsSimplePath (y :: (m' ++ [w])) ∧
      pathSet (y :: (m' ++ [w])) = pathSet (arcPath b) ∧ ({b.1, b.2.2} : Set E) = {y, w} := by
    obtain ⟨b1, mb, b2⟩ := b
    rcases hyb with h | h
    · simp only at h; subst h; exact ⟨mb, b2, hs _ hb, rfl, rfl⟩
    · simp only [mem_singleton_iff] at h; subst h
      refine ⟨mb.reverse, b1, ?_, ?_, pair_comm _ _⟩
      · have := (hs _ hb).reverse
        simpa [arcPath] using this
      · rw [arcPath_mk, ← pathSet_reverse]
        simp
  have hyw : y ≠ w := by
    have := hbP.1
    rw [List.nodup_cons] at this
    exact fun h => this.1 (h ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hab : (x, m, y) ≠ b := Ne.symm hba
  have hIab : pathSet (x :: (m ++ [y])) ∩ pathSet (y :: (m' ++ [w])) ⊆ {x, y} ∩ {y, w} := by
    intro z hz
    have := hI _ ha b hb hab ⟨hz.1, hbS ▸ hz.2⟩
    rwa [hbE] at this
  set 𝓐' := (𝓐.erase (x, m, y)).erase b with h𝓐'
  have hmem' : ∀ {c}, c ∈ 𝓐' → c ∈ 𝓐 ∧ c ≠ (x, m, y) ∧ c ≠ b := fun hc => by
    obtain ⟨hcb, hc⟩ := Finset.mem_erase.1 hc
    obtain ⟨hca, hc⟩ := Finset.mem_erase.1 hc
    exact ⟨hc, hca, hcb⟩
  have hcard' : 𝓐'.card + 2 = n := by
    rw [h𝓐', Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hba, hb⟩),
      Finset.card_erase_of_mem ha, ← hn]
    have : 2 ≤ 𝓐.card := by
      have h2 : ({(x, m, y), b} : Finset _) ⊆ 𝓐 := by
        intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact ha
        · rw [Finset.mem_singleton.1 hc]; exact hb
      have := Finset.card_le_card h2
      rwa [Finset.card_pair hab] at this
    omega
  have hunion : ⋃ c ∈ 𝓐, pathSet (arcPath c) =
      pathSet (x :: (m ++ [y])) ∪ pathSet (y :: (m' ++ [w])) ∪ ⋃ c ∈ 𝓐', pathSet (arcPath c) := by
    have h𝓐 : 𝓐 = insert (x, m, y) (insert b 𝓐') := by
      rw [h𝓐', Finset.insert_erase (Finset.mem_erase.2 ⟨hba, hb⟩), Finset.insert_erase ha]
    conv_lhs => rw [h𝓐]
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, hbS, arcPath_mk, union_assoc]
  -- the arcs other than `a`, `b` miss `y`
  have hfary : ∀ c ∈ 𝓐', y ∉ ({c.1, c.2.2} : Set E) := fun c hc hyc => by
    obtain ⟨hc, hca, hcb⟩ := hmem' hc
    rcases two _ ha b hb hab y (by simp) (by rw [hbE]; simp) c hc hyc with h | h
    · exact hca h
    · exact hcb h
  by_cases hwx : w = x
  · -- `a` and `b` close up to a simple polygon
    subst w
    have hfar : ∀ c ∈ 𝓐', ∀ v ∈ ({c.1, c.2.2} : Set E), v ≠ x ∧ v ≠ y := by
      intro c hc v hvc
      refine ⟨fun hv => ?_, fun hv => hfary c hc (hv ▸ hvc)⟩
      subst hv
      obtain ⟨hc, hca, hcb⟩ := hmem' hc
      rcases two _ ha b hb hab v (by simp) (by rw [hbE]; simp) c hc hvc with h | h
      · exact hca h
      · exact hcb h
    have hmeet : pathSet (x :: (m ++ [y])) ∩ pathSet (y :: (m' ++ [x])) ⊆ {x, y} :=
      fun v hv => (hIab hv).1
    have h3 : 1 ≤ m.length + m'.length := by
      by_contra h3
      have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hm' : m' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hm hm'
      have hseg : segment ℝ x y ⊆ {x, y} := fun v hv => hmeet ⟨by
        simp [pathSet_cons_cons, hv], by
        simp [pathSet_cons_cons, segment_symm ℝ y x, hv]⟩
      exact hxy (eq_of_segment_subset_pair hseg)
    have hpoly := IsSimplePolygon.of_join (hs _ ha) hbP hmeet h3
    have hpolyS : polygonSet (x :: (m ++ y :: m')) =
        pathSet (x :: (m ++ [y])) ∪ pathSet (y :: (m' ++ [x])) := by
      rw [polygonSet, show x :: (m ++ y :: m' ++ [x]) = (x :: m) ++ y :: (m' ++ [x]) by simp,
        pathSet_append_cons]
      simp
    obtain ⟨N', hN's, hN'd, hN'u⟩ := ih 𝓐'.card (by omega) 𝓐'
      (fun c hc => hs c (hmem' hc).1)
      (fun c hc c' hc' hne => hI c (hmem' hc).1 c' (hmem' hc').1 hne)
      (by
        intro c hc v hv
        obtain ⟨d, hd, hdc, hvd, huniq⟩ := hdeg c (hmem' hc).1 v hv
        refine ⟨d, ?_, hdc, hvd, fun c' hc' hvc' => huniq c' (hmem' hc').1 hvc'⟩
        refine Finset.mem_erase.2 ⟨fun hdb => ?_, Finset.mem_erase.2 ⟨fun hda => ?_, hd⟩⟩
        · rw [hdb, hbE] at hvd
          rcases hvd with h | h
          · exact (hfar c hc v hv).2 h
          · exact (hfar c hc v hv).1 (mem_singleton_iff.1 h)
        · rw [hda] at hvd
          rcases hvd with h | h
          · exact (hfar c hc v hv).1 h
          · exact (hfar c hc v hv).2 (mem_singleton_iff.1 h))
      rfl
    -- the polygon misses the other arcs
    have hdisj : ∀ c ∈ 𝓐', Disjoint (polygonSet (x :: (m ++ y :: m'))) (pathSet (arcPath c)) := by
      intro c hc
      obtain ⟨hcA, hca, hcb⟩ := hmem' hc
      rw [hpolyS, Set.disjoint_left]
      rintro v (hv | hv) hvc
      · obtain ⟨hv1, hv2⟩ := hI _ ha c hcA (Ne.symm hca) ⟨hv, hvc⟩
        rcases hv1 with hv1 | hv1
        · exact (hfar c hc v hv2).1 hv1
        · exact (hfar c hc v hv2).2 hv1
      · obtain ⟨hv1, hv2⟩ := hI b hb c hcA (Ne.symm hcb) ⟨hbS ▸ hv, hvc⟩
        rw [hbE] at hv1
        rcases hv1 with rfl | hv1
        · exact (hfar c hc _ hv2).2 rfl
        · rw [mem_singleton_iff] at hv1; subst hv1
          exact (hfar c hc _ hv2).1 rfl
    refine ⟨insert (x :: (m ++ y :: m')) N', ?_, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hpoly
      · exact hN's l hl
    · have hsub : ∀ l ∈ N', polygonSet l ⊆ ⋃ c ∈ 𝓐', pathSet (arcPath c) := fun l hl => by
        rw [← hN'u]; exact subset_biUnion_of_mem (u := fun l => polygonSet l) hl
      have hpd : ∀ l ∈ N', Disjoint (polygonSet (x :: (m ++ y :: m'))) (polygonSet l) := by
        intro l hl
        refine Disjoint.mono_right (hsub l hl) ?_
        rw [Set.disjoint_iUnion₂_right]
        exact fun c hc => hdisj c hc
      intro l hl l' hl' hne
      rcases Finset.mem_insert.1 hl with rfl | hl <;>
        rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact absurd rfl hne
      · exact hpd l' hl'
      · exact (hpd l hl).symm
      · exact hN'd l hl l' hl' hne
    · rw [Finset.set_biUnion_insert, hN'u, hunion, hpolyS]
  · -- `a` and `b` join up to one arc
    have hxb : x ∉ ({y, w} : Set E) := by
      rintro (h | h)
      · exact hxy h
      · exact hwx (mem_singleton_iff.1 h).symm
    have hmeet : pathSet (x :: (m ++ [y])) ∩ pathSet (y :: (m' ++ [w])) ⊆ {y} := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := hIab hv
      rcases hv1 with rfl | hv1
      · exact (hxb hv2).elim
      · exact hv1
    set c₀ : E × List E × E := (x, m ++ y :: m', w) with hc₀
    have hc₀P : arcPath c₀ = x :: (m ++ y :: (m' ++ [w])) := by simp [hc₀, arcPath]
    have hc₀s : IsSimplePath (arcPath c₀) := by
      rw [hc₀P]; exact (hs _ ha).join hbP hmeet
    have hc₀S : pathSet (arcPath c₀) = pathSet (x :: (m ++ [y])) ∪ pathSet (y :: (m' ++ [w])) := by
      rw [hc₀P, show x :: (m ++ y :: (m' ++ [w])) = (x :: m) ++ y :: (m' ++ [w]) by simp,
        pathSet_append_cons]
      simp
    have hc₀E : ({c₀.1, c₀.2.2} : Set E) = {x, w} := rfl
    have hc₀A : c₀ ∉ 𝓐 := by
      intro hc
      have hne : (x, m, y) ≠ c₀ := by
        intro h
        rw [hc₀, Prod.mk.injEq, Prod.mk.injEq] at h
        exact hyw h.2.2
      have hy : y ∈ pathSet (arcPath (x, m, y)) ∩ pathSet (arcPath c₀) := by
        refine ⟨mem_pathSet_of_mem (by simp [arcPath]), ?_⟩
        rw [hc₀S]; exact Or.inl (mem_pathSet_of_mem (by simp))
      obtain ⟨-, hy2⟩ := hI _ ha c₀ hc hne hy
      rw [hc₀E] at hy2
      rcases hy2 with h | h
      · exact hxy h.symm
      · exact hyw (mem_singleton_iff.1 h)
    set 𝓐'' := insert c₀ 𝓐' with h𝓐''
    have hmem'' : ∀ {c}, c ∈ 𝓐'' → c = c₀ ∨ c ∈ 𝓐' := fun hc => Finset.mem_insert.1 hc
    have hcard'' : 𝓐''.card < n := by
      have := Finset.card_insert_le c₀ 𝓐'
      rw [h𝓐'']
      omega
    -- the arcs at `x` and at `w`
    have hatx : ∀ c ∈ 𝓐', x ∈ ({c.1, c.2.2} : Set E) → ∀ c' ∈ 𝓐', x ∈ ({c'.1, c'.2.2} : Set E) →
        c = c' := by
      intro c hc hxc c' hc' hxc'
      obtain ⟨hcA, hca, -⟩ := hmem' hc
      obtain ⟨hc'A, hc'a, -⟩ := hmem' hc'
      rcases two _ ha c hcA (Ne.symm hca) x (by simp) hxc c' hc'A hxc' with h | h
      · exact absurd h hc'a
      · exact h.symm
    have hatw : ∀ c ∈ 𝓐', w ∈ ({c.1, c.2.2} : Set E) → ∀ c' ∈ 𝓐', w ∈ ({c'.1, c'.2.2} : Set E) →
        c = c' := by
      intro c hc hwc c' hc' hwc'
      obtain ⟨hcA, -, hcb⟩ := hmem' hc
      obtain ⟨hc'A, -, hc'b⟩ := hmem' hc'
      rcases two b hb c hcA (Ne.symm hcb) w (by rw [hbE]; simp) hwc c' hc'A hwc' with h | h
      · exact absurd h hc'b
      · exact h.symm
    have hIc₀ : ∀ c ∈ 𝓐', pathSet (arcPath c₀) ∩ pathSet (arcPath c) ⊆
        ({c₀.1, c₀.2.2} : Set E) ∩ {c.1, c.2.2} := by
      intro c hc v ⟨hv, hvc⟩
      obtain ⟨hcA, hca, hcb⟩ := hmem' hc
      rw [hc₀S] at hv
      rcases hv with hv | hv
      · obtain ⟨hv1, hv2⟩ := hI _ ha c hcA (Ne.symm hca) ⟨hv, hvc⟩
        rcases hv1 with rfl | hv1
        · exact ⟨Or.inl rfl, hv2⟩
        · rw [mem_singleton_iff] at hv1; subst hv1
          exact (hfary c hc hv2).elim
      · obtain ⟨hv1, hv2⟩ := hI b hb c hcA (Ne.symm hcb) ⟨hbS ▸ hv, hvc⟩
        rw [hbE] at hv1
        rcases hv1 with rfl | hv1
        · exact (hfary c hc hv2).elim
        · exact ⟨Or.inr hv1, hv2⟩
    obtain ⟨N, hNs, hNd, hNu⟩ := ih 𝓐''.card hcard'' 𝓐''
      (by
        intro c hc
        rcases hmem'' hc with rfl | hc
        · exact hc₀s
        · exact hs c (hmem' hc).1)
      (by
        intro c hc c' hc' hne
        rcases hmem'' hc with rfl | hc <;> rcases hmem'' hc' with rfl | hc'
        · exact absurd rfl hne
        · exact hIc₀ c' hc'
        · rw [inter_comm, inter_comm ({c.1, c.2.2} : Set E)]; exact hIc₀ c hc
        · exact hI c (hmem' hc).1 c' (hmem' hc').1 hne)
      (by
        intro c hc v hv
        rcases hmem'' hc with rfl | hc
        · -- the joined arc
          rw [hc₀E] at hv
          rcases hv with rfl | hv
          · obtain ⟨d, hd, hda, hvd, huniq⟩ := hdeg _ ha v (by simp)
            have hdb : d ≠ b := fun h => hxb (by rw [← hbE, ← h]; exact hvd)
            have hd' : d ∈ 𝓐' := Finset.mem_erase.2 ⟨hdb, Finset.mem_erase.2 ⟨hda, hd⟩⟩
            refine ⟨d, Finset.mem_insert_of_mem hd', fun h => hc₀A (h ▸ hd), hvd, ?_⟩
            intro c hc hvc
            rcases hmem'' hc with rfl | hc
            · exact Or.inl rfl
            · exact Or.inr (hatx c hc hvc d hd' hvd)
          · rw [mem_singleton_iff] at hv; subst hv
            obtain ⟨d, hd, hdb, hvd, huniq⟩ := hdeg b hb v (by rw [hbE]; simp)
            have hda : d ≠ (x, m, y) := by
              rintro rfl
              rcases hvd with h | h
              · exact hwx h
              · exact hyw (mem_singleton_iff.1 h).symm
            have hd' : d ∈ 𝓐' := Finset.mem_erase.2 ⟨hdb, Finset.mem_erase.2 ⟨hda, hd⟩⟩
            refine ⟨d, Finset.mem_insert_of_mem hd', fun h => hc₀A (h ▸ hd), hvd, ?_⟩
            intro c hc hvc
            rcases hmem'' hc with rfl | hc
            · exact Or.inl rfl
            · exact Or.inr (hatw c hc hvc d hd' hvd)
        · -- an old arc
          obtain ⟨hcA, hca, hcb⟩ := hmem' hc
          obtain ⟨d, hd, hdc, hvd, huniq⟩ := hdeg c hcA v hv
          by_cases hdab : d = (x, m, y) ∨ d = b
          · -- `v` is `x` or `w`, and the partner is the joined arc
            have hvxw : v = x ∨ v = w := by
              rcases hdab with rfl | rfl
              · rcases hvd with h | h
                · exact Or.inl h
                · have h' : v = y := h
                  exact (hfary c hc (h' ▸ hv)).elim
              · rw [hbE] at hvd
                rcases hvd with h | h
                · exact (hfary c hc (h ▸ hv)).elim
                · exact Or.inr (mem_singleton_iff.1 h)
            refine ⟨c₀, Finset.mem_insert_self _ _, fun h => hc₀A (h ▸ hcA), ?_, ?_⟩
            · rcases hvxw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            · intro c' hc' hvc'
              rcases hmem'' hc' with rfl | hc'A
              · exact Or.inr rfl
              · rcases hvxw with h | h
                · exact Or.inl (hatx c' hc'A (h ▸ hvc') c hc (h ▸ hv))
                · exact Or.inl (hatw c' hc'A (h ▸ hvc') c hc (h ▸ hv))
          · push Not at hdab
            have hd' : d ∈ 𝓐' := Finset.mem_erase.2 ⟨hdab.2, Finset.mem_erase.2 ⟨hdab.1, hd⟩⟩
            refine ⟨d, Finset.mem_insert_of_mem hd', hdc, hvd, ?_⟩
            intro c' hc' hvc'
            rcases hmem'' hc' with rfl | hc'
            · -- the joined arc does not end at `v`
              exfalso
              rcases hvc' with rfl | hv'
              · rcases two _ ha c hcA (Ne.symm hca) _ (by simp) hv d hd hvd with h | h
                · exact hdab.1 h
                · exact hdc h
              · rw [mem_singleton_iff] at hv'; subst hv'
                rcases two b hb c hcA (Ne.symm hcb) _ (by rw [hbE]; simp) hv d hd hvd with h | h
                · exact hdab.2 h
                · exact hdc h
            · exact huniq c' (hmem' hc').1 hvc')
      rfl
    refine ⟨N, hNs, hNd, ?_⟩
    rw [hNu, hunion, h𝓐'', Finset.set_biUnion_insert, hc₀S]

omit [AddCommGroup E] [Module ℝ E] in
/-- The arc of an edge. -/
theorem arcPath_edge (e : E × E) : arcPath (e.1, ([] : List E), e.2) = [e.1, e.2] := rfl

/-- The path through two points is their segment. -/
theorem pathSet_two (x y : E) : pathSet [x, y] = segment ℝ x y := by
  rw [pathSet_cons_cons, pathSet_singleton, union_eq_left, singleton_subset_iff]
  exact right_mem_segment ℝ x y

/-- An edge with distinct ends is a simple path. -/
theorem isSimplePath_edge {x y : E} (h : x ≠ y) : IsSimplePath [x, y] := by
  refine ⟨by simp [h], fun e he f hf hef => ?_⟩
  simp only [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton] at he hf
  exact absurd (he.trans hf.symm) hef

/-- **Wall edges and crossing arcs of a simple polygon make up disjoint simple polygons.** Let `F`
be a set of edges of a simple polygon `g`, and `𝓟` finitely many pairwise disjoint simple paths
between vertices of `g`, each meeting `g` only in its ends. Suppose that at every vertex of `g`
exactly one of the two edges is in `F` if the vertex is an end of one of the paths, and none or
both otherwise. Then the edges of `F` together with the paths are the union of finitely many
pairwise disjoint simple polygons. -/
theorem exists_simplePolygons_of_edges [DecidableEq E] {g : List E} (hg : IsSimplePolygon g)
    (F : Finset (E × E)) (hF : ∀ e ∈ F, e ∈ cycleEdges g) (𝓟 : Finset (E × List E × E))
    (hPs : ∀ a ∈ 𝓟, IsSimplePath (arcPath a)) (hPg : ∀ a ∈ 𝓟, a.1 ∈ g ∧ a.2.2 ∈ g)
    (hPI : ∀ a ∈ 𝓟, pathSet (arcPath a) ∩ polygonSet g ⊆ {a.1, a.2.2})
    (hPd : ∀ a ∈ 𝓟, ∀ b ∈ 𝓟, a ≠ b → Disjoint (pathSet (arcPath a)) (pathSet (arcPath b)))
    (hv : ∀ e ∈ cycleEdges g, ∀ f ∈ cycleEdges g, e.2 = f.1 →
      ((∃ a ∈ 𝓟, e.2 ∈ ({a.1, a.2.2} : Set E)) → (e ∈ F ↔ f ∉ F)) ∧
      ((¬ ∃ a ∈ 𝓟, e.2 ∈ ({a.1, a.2.2} : Set E)) → (e ∈ F ↔ f ∈ F))) :
    ∃ N : Finset (List E), (∀ l ∈ N, IsSimplePolygon l) ∧
      (∀ l ∈ N, ∀ l' ∈ N, l ≠ l' → Disjoint (polygonSet l) (polygonSet l')) ∧
      ⋃ l ∈ N, polygonSet l = (⋃ e ∈ F, segment ℝ e.1 e.2) ∪ ⋃ a ∈ 𝓟, pathSet (arcPath a) := by
  classical
  set ι : E × E → E × List E × E := fun e => (e.1, [], e.2) with hι
  have hιinj : Function.Injective ι := fun e f h => by
    simp only [hι, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2
  have hιS : ∀ e, pathSet (arcPath (ι e)) = segment ℝ e.1 e.2 := fun e => by
    rw [hι, arcPath_edge, pathSet_two]
  have hιE : ∀ e, ({(ι e).1, (ι e).2.2} : Set E) = {e.1, e.2} := fun _ => rfl
  have hne : ∀ e ∈ cycleEdges g, e.1 ≠ e.2 := fun e he => hg.fst_ne_snd he
  have hu1 : ∀ e ∈ cycleEdges g, ∀ f ∈ cycleEdges g, e.1 = f.1 → e = f := fun e he f hf h =>
    List.inj_on_of_nodup_map (f := Prod.fst) (by rw [map_fst_cycleEdges]; exact hg.nodup) he hf h
  have hu2 : ∀ e ∈ cycleEdges g, ∀ f ∈ cycleEdges g, e.2 = f.2 → e = f := fun e he f hf h =>
    List.inj_on_of_nodup_map (f := Prod.snd)
      (by rw [map_snd_cycleEdges]; exact List.nodup_rotate.2 hg.nodup) he hf h
  -- the paths are not edges
  have hPne : ∀ a ∈ 𝓟, ∀ e ∈ cycleEdges g, ι e ≠ a := by
    intro a ha e he h
    have hseg : segment ℝ e.1 e.2 ⊆ {e.1, e.2} := fun z hz => by
      have := hPI a ha ⟨by rw [← h, hιS]; exact hz, segment_subset_polygonSet he hz⟩
      rwa [← h] at this
    exact hne e he (eq_of_segment_subset_pair hseg)
  -- the ends of the paths lie on a single path
  have hPu : ∀ a ∈ 𝓟, ∀ b ∈ 𝓟, ∀ z, z ∈ ({a.1, a.2.2} : Set E) → z ∈ ({b.1, b.2.2} : Set E) →
      a = b := by
    intro a ha b hb z hza hzb
    by_contra hab
    have hzA : ∀ c : E × List E × E, z ∈ ({c.1, c.2.2} : Set E) → z ∈ pathSet (arcPath c) := by
      rintro ⟨c1, cm, c2⟩ hz
      rcases hz with rfl | hz
      · exact mem_pathSet_of_mem (by simp [arcPath])
      · rw [mem_singleton_iff] at hz; subst hz
        exact mem_pathSet_of_mem (by simp [arcPath])
    exact Set.disjoint_left.1 (hPd a ha b hb hab) (hzA a hza) (hzA b hzb)
  set 𝓐 := F.image ι ∪ 𝓟 with h𝓐
  have hmem : ∀ {c}, c ∈ 𝓐 → (∃ e ∈ F, ι e = c) ∨ c ∈ 𝓟 := fun hc => by
    rcases Finset.mem_union.1 hc with hc | hc
    · exact Or.inl (Finset.mem_image.1 hc)
    · exact Or.inr hc
  have hFA : ∀ e ∈ F, ι e ∈ 𝓐 := fun e he => Finset.mem_union_left _ (Finset.mem_image_of_mem ι he)
  have hPA : ∀ a ∈ 𝓟, a ∈ 𝓐 := fun a ha => Finset.mem_union_right _ ha
  -- the two edges at a vertex
  have hat : ∀ e ∈ cycleEdges g, ∀ z ∈ ({e.1, e.2} : Set E), ∀ ein ∈ cycleEdges g, ein.2 = z →
      ∀ eout ∈ cycleEdges g, eout.1 = z → e = ein ∨ e = eout := by
    intro e he z hz ein hein hzin eout heout hzout
    rcases hz with rfl | hz
    · exact Or.inr (hu1 e he eout heout hzout.symm)
    · rw [mem_singleton_iff] at hz; subst hz
      exact Or.inl (hu2 e he ein hein hzin.symm)
  -- the arcs at an end
  have hdeg2 : ∀ c ∈ 𝓐, ∀ z ∈ ({c.1, c.2.2} : Set E), ∃ u ∈ 𝓐, ∃ v ∈ 𝓐, u ≠ v ∧
      z ∈ ({u.1, u.2.2} : Set E) ∧ z ∈ ({v.1, v.2.2} : Set E) ∧
      ∀ c' ∈ 𝓐, z ∈ ({c'.1, c'.2.2} : Set E) → c' = u ∨ c' = v := by
    intro c hc z hz
    have hzg : z ∈ g := by
      rcases hmem hc with ⟨e, he, rfl⟩ | hc
      · rcases hz with rfl | hz
        · exact fst_mem_of_mem_cycleEdges (hF e he)
        · rw [mem_singleton_iff] at hz; subst hz; exact snd_mem_of_mem_cycleEdges (hF e he)
      · rcases hz with rfl | hz
        · exact (hPg c hc).1
        · rw [mem_singleton_iff] at hz; subst hz; exact (hPg c hc).2
    obtain ⟨y₀, hin⟩ := exists_mem_cycleEdges_snd hzg
    obtain ⟨y₁, hout⟩ := exists_mem_cycleEdges_fst hzg
    have hio : (y₀, z) ≠ (z, y₁) := fun h => hne _ hin (Prod.mk.inj h).1
    obtain ⟨hQ, hnQ⟩ := hv _ hin _ hout rfl
    have hzin : z ∈ ({(y₀, z).1, (y₀, z).2} : Set E) := by simp
    have hzout : z ∈ ({(z, y₁).1, (z, y₁).2} : Set E) := by simp
    -- every arc at `z` is one of the two edges or a path
    have hcases : ∀ c' ∈ 𝓐, z ∈ ({c'.1, c'.2.2} : Set E) →
        (c' = ι (y₀, z) ∧ (y₀, z) ∈ F) ∨ (c' = ι (z, y₁) ∧ (z, y₁) ∈ F) ∨ c' ∈ 𝓟 := by
      intro c' hc' hzc'
      rcases hmem hc' with ⟨e, he, rfl⟩ | hc'
      · rcases hat e (hF e he) z hzc' _ hin rfl _ hout rfl with rfl | rfl
        · exact Or.inl ⟨rfl, he⟩
        · exact Or.inr (Or.inl ⟨rfl, he⟩)
      · exact Or.inr (Or.inr hc')
    by_cases hz𝓟 : ∃ a ∈ 𝓟, (y₀, z).2 ∈ ({a.1, a.2.2} : Set E)
    · obtain ⟨a, ha, hza⟩ := hz𝓟
      have hiff := hQ ⟨a, ha, hza⟩
      by_cases hinF : (y₀, z) ∈ F
      · refine ⟨ι (y₀, z), hFA _ hinF, a, hPA a ha, hPne a ha _ hin, hzin, hza, ?_⟩
        intro c' hc' hzc'
        rcases hcases c' hc' hzc' with ⟨rfl, -⟩ | ⟨-, h⟩ | hc'
        · exact Or.inl rfl
        · exact absurd h (hiff.1 hinF)
        · exact Or.inr (hPu c' hc' a ha z hzc' hza)
      · have houtF : (z, y₁) ∈ F := by
          by_contra h
          exact hinF (hiff.2 h)
        refine ⟨ι (z, y₁), hFA _ houtF, a, hPA a ha, hPne a ha _ hout, hzout, hza, ?_⟩
        intro c' hc' hzc'
        rcases hcases c' hc' hzc' with ⟨-, h⟩ | ⟨rfl, -⟩ | hc'
        · exact absurd h hinF
        · exact Or.inl rfl
        · exact Or.inr (hPu c' hc' a ha z hzc' hza)
    · have hiff := hnQ hz𝓟
      -- `c` is an edge of `F` at `z`, so both edges at `z` are in `F`
      have hboth : (y₀, z) ∈ F ∧ (z, y₁) ∈ F := by
        rcases hcases c hc hz with ⟨-, h⟩ | ⟨-, h⟩ | hc𝓟
        · exact ⟨h, hiff.1 h⟩
        · exact ⟨hiff.2 h, h⟩
        · exact absurd ⟨c, hc𝓟, hz⟩ hz𝓟
      refine ⟨ι (y₀, z), hFA _ hboth.1, ι (z, y₁), hFA _ hboth.2, fun h => hio (hιinj h),
        hzin, hzout, ?_⟩
      intro c' hc' hzc'
      rcases hcases c' hc' hzc' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hc'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ⟨c', hc', hzc'⟩ hz𝓟
  obtain ⟨N, hNs, hNd, hNu⟩ := exists_simplePolygons_of_arcs 𝓐
    (by
      intro c hc
      rcases hmem hc with ⟨e, he, rfl⟩ | hc
      · rw [hι, arcPath_edge]; exact isSimplePath_edge (hne e (hF e he))
      · exact hPs c hc)
    (by
      -- an edge and a path meet in common ends, which are vertices
      have hEP : ∀ e ∈ F, ∀ a ∈ 𝓟, segment ℝ e.1 e.2 ∩ pathSet (arcPath a) ⊆
          ({e.1, e.2} : Set E) ∩ {a.1, a.2.2} := by
        intro e he a ha z ⟨hze, hza⟩
        have hz : z ∈ ({a.1, a.2.2} : Set E) :=
          hPI a ha ⟨hza, segment_subset_polygonSet (hF e he) hze⟩
        have hzg : z ∈ g := by
          rcases hz with rfl | hz
          · exact (hPg a ha).1
          · rw [mem_singleton_iff] at hz; subst hz; exact (hPg a ha).2
        rcases hg.eq_or_eq_of_mem_segment hzg (hF e he) hze with rfl | rfl
        · exact ⟨Or.inl rfl, hz⟩
        · exact ⟨Or.inr rfl, hz⟩
      intro c hc c' hc' hcc'
      rcases hmem hc with ⟨e, he, rfl⟩ | hc <;> rcases hmem hc' with ⟨f, hf, rfl⟩ | hc'
      · rw [hιS, hιS, hιE, hιE]
        exact hg.segment_inter_subset e (hF e he) f (hF f hf) fun h => hcc' (h ▸ rfl)
      · rw [hιS, hιE]; exact hEP e he c' hc'
      · rw [hιS, hιE, inter_comm, inter_comm ({c.1, c.2.2} : Set E)]; exact hEP f hf c hc
      · rw [(hPd c hc c' hc' hcc').inter_eq]; exact empty_subset _)
    (by
      intro c hc z hz
      obtain ⟨u, hu, v, hv', huv, hzu, hzv, huniq⟩ := hdeg2 c hc z hz
      rcases huniq c hc hz with rfl | rfl
      · exact ⟨v, hv', huv.symm, hzv, huniq⟩
      · exact ⟨u, hu, huv, hzu, fun c' hc' hzc' => (huniq c' hc' hzc').symm⟩)
  refine ⟨N, hNs, hNd, ?_⟩
  rw [hNu, h𝓐, Finset.set_biUnion_union, Finset.set_biUnion_finset_image]
  simp only [hιS]

end ArcSystem

end FCT.Geometry
