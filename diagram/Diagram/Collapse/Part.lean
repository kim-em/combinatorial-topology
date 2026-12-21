module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Basic

/-!
# Diagram.Collapse.Part — partitions by least representatives

The quotients of K3 (PLAN §7.3) are partitions of the node set `{0, …, n-1}` of a finite
graph.  A partition is a list `π` with `π[i]` the representative of `i`.  It is *canonical*
(`Canon π n`) when every representative is the least element of its class: then two canonical
partitions with the same classes are equal lists (`Canon.ext`).

* `Part.union π a b` merges the classes of `a` and `b`; the new representative is the smaller.
* `join π S` folds `union` over a list of pairs.  `join_isJoin`: it is the **least** partition
  coarser than `π` that merges every pair of `S` (`IsJoin`, stated without the fold).  Hence the
  result depends only on the *set* of pairs (`join_perm`, order independence).
* `classes π n` counts the classes.  A genuine merge removes exactly one (`classes_union`),
  so no sequence of genuine merges is longer than `n` (termination).

Union-find with path compression or union by rank (homotopy-rs uses `petgraph`'s) chooses other
representatives; it has the same classes, and its canonical form is this one.
-/

@[expose] public section

namespace Diagram.Collapse

/-- A partition of `{0, …, n-1}` by representatives. -/
abbrev Part := List Nat

/-- The representative of `i` (`i` itself outside the list). -/
def rp (π : Part) (i : Nat) : Nat := π.getD i i

/-- The discrete partition. -/
def Part.discrete (n : Nat) : Part := List.range n

/-- Merge the classes of `a` and `b`.  The new representative is the smaller one. -/
def Part.union (π : Part) (a b : Nat) : Part :=
  π.map fun r => if r = rp π a ∨ r = rp π b then min (rp π a) (rp π b) else r

/-- Fold `union` over a list of pairs. -/
def join (π : Part) (S : List (Nat × Nat)) : Part :=
  S.foldl (fun π m => π.union m.1 m.2) π

/-- Canonical partitions of `{0, …, n-1}`: representatives are least in their class. -/
structure Canon (π : Part) (n : Nat) : Prop where
  len : π.length = n
  le : ∀ i < n, rp π i ≤ i
  idem : ∀ i < n, rp π (rp π i) = rp π i

/-- The number of classes. -/
def classes (π : Part) (n : Nat) : Nat := ((Finset.range n).filter fun i => rp π i = i).card

/-- `π'` is the join of `π` with the pairs `S` among partitions of `{0, …, n-1}`: it is
canonical, coarser than `π`, merges every pair, and is finer than every other such. -/
structure IsJoin (n : Nat) (π : Part) (S : List (Nat × Nat)) (π' : Part) : Prop where
  canon : Canon π' n
  coarser : ∀ u < n, ∀ v < n, rp π u = rp π v → rp π' u = rp π' v
  merges : ∀ m ∈ S, rp π' m.1 = rp π' m.2
  least : ∀ {α : Type} (ρ : Nat → α), (∀ u < n, ∀ v < n, rp π u = rp π v → ρ u = ρ v) →
    (∀ m ∈ S, ρ m.1 = ρ m.2) → ∀ u < n, ∀ v < n, rp π' u = rp π' v → ρ u = ρ v

/-! ## Basic facts -/

theorem rp_of_lt {π : Part} {i : Nat} (h : i < π.length) : rp π i = π[i] := by
  simp [rp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem rp_lt {π : Part} {n : Nat} (hc : Canon π n) {i : Nat} (hi : i < n) : rp π i < n :=
  lt_of_le_of_lt (hc.le i hi) hi

theorem rp_discrete {n i : Nat} (hi : i < n) : rp (Part.discrete n) i = i := by
  rw [rp_of_lt (by simpa [Part.discrete] using hi)]; simp [Part.discrete]

theorem canon_discrete (n : Nat) : Canon (Part.discrete n) n :=
  ⟨by simp [Part.discrete], fun i hi => by rw [rp_discrete hi],
   fun i hi => by rw [rp_discrete hi, rp_discrete hi]⟩

theorem length_union (π : Part) (a b : Nat) : (π.union a b).length = π.length := by
  simp [Part.union]

theorem rp_union {π : Part} {a b i : Nat} (hi : i < π.length) :
    rp (π.union a b) i = if rp π i = rp π a ∨ rp π i = rp π b then min (rp π a) (rp π b)
      else rp π i := by
  rw [rp_of_lt (by rw [length_union]; exact hi), rp_of_lt hi]
  simp [Part.union]

/-- Merging two elements of one class changes nothing. -/
theorem union_of_same {π : Part} {a b : Nat} (e : rp π a = rp π b) : π.union a b = π := by
  apply List.ext_getElem (by rw [length_union])
  intro i h1 h2
  rw [← rp_of_lt h1, ← rp_of_lt h2, rp_union h2]
  split_ifs with h
  · rw [e, min_self]; rcases h with h | h <;> simp [h, e]
  · rfl

/-- A canonical partition is determined by its classes. -/
theorem Canon.ext {π π' : Part} {n : Nat} (h : Canon π n) (h' : Canon π' n)
    (e : ∀ u < n, ∀ v < n, rp π u = rp π v ↔ rp π' u = rp π' v) : π = π' := by
  apply List.ext_getElem (by rw [h.len, h'.len])
  intro i hi hi'
  rw [← rp_of_lt hi, ← rp_of_lt hi']
  have hin : i < n := h.len ▸ hi
  have r1 := rp_lt h hin
  have r2 := rp_lt h' hin
  apply le_antisymm
  · -- `rp π' i` is in the `π`-class of `i`, and `rp π i` is least there.
    have : rp π (rp π' i) = rp π i :=
      ((e _ r2 _ hin).mpr (h'.idem i hin))
    calc rp π i = rp π (rp π' i) := this.symm
      _ ≤ rp π' i := h.le _ r2
  · have : rp π' (rp π i) = rp π' i := (e _ r1 _ hin).mp (h.idem i hin)
    calc rp π' i = rp π' (rp π i) := this.symm
      _ ≤ rp π i := h'.le _ r1

/-! ## One merge -/

section Union

variable {π : Part} {n a b : Nat}

theorem union_same (hc : Canon π n) {u v : Nat} (hu : u < n)
    (hv : v < n) :
    rp (π.union a b) u = rp (π.union a b) v ↔
      rp π u = rp π v ∨ ((rp π u = rp π a ∨ rp π u = rp π b) ∧
        (rp π v = rp π a ∨ rp π v = rp π b)) := by
  have hl : ∀ {i}, i < n → i < π.length := fun h => hc.len ▸ h
  rw [rp_union (hl hu), rp_union (hl hv)]
  have hm : min (rp π a) (rp π b) = rp π a ∨ min (rp π a) (rp π b) = rp π b := by omega
  split_ifs with h1 h2 h2 <;> constructor <;> intro h <;> omega

theorem canon_union (hc : Canon π n) (ha : a < n) (hb : b < n) : Canon (π.union a b) n := by
  have hl : ∀ {i}, i < n → i < π.length := fun h => hc.len ▸ h
  refine ⟨by rw [length_union, hc.len], fun i hi => ?_, fun i hi => ?_⟩
  · rw [rp_union (hl hi)]
    split_ifs with h
    · have := hc.le i hi; omega
    · exact hc.le i hi
  · have hA := rp_lt hc ha
    have hB := rp_lt hc hb
    have hAA := hc.idem a ha
    have hBB := hc.idem b hb
    rw [rp_union (hl hi)]
    split_ifs with h
    · have hm : min (rp π a) (rp π b) < n := by omega
      rw [rp_union (hl hm)]
      rcases Nat.le_total (rp π a) (rp π b) with hab | hab
      · rw [min_eq_left hab, hAA]; simp
      · rw [min_eq_right hab, hBB]; simp
    · have hr := rp_lt hc hi
      rw [rp_union (hl hr), hc.idem i hi]; simp [h]

theorem union_coarser (hc : Canon π n) {u v : Nat} (hu : u < n)
    (hv : v < n) (h : rp π u = rp π v) : rp (π.union a b) u = rp (π.union a b) v :=
  (union_same hc hu hv).mpr (Or.inl h)

theorem union_merges (hc : Canon π n) (ha : a < n) (hb : b < n) :
    rp (π.union a b) a = rp (π.union a b) b :=
  (union_same hc ha hb).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)

theorem union_least (hc : Canon π n) (ha : a < n) (hb : b < n) {α : Type} (ρ : Nat → α)
    (hρ : ∀ u < n, ∀ v < n, rp π u = rp π v → ρ u = ρ v) (hab : ρ a = ρ b) {u v : Nat}
    (hu : u < n) (hv : v < n) (h : rp (π.union a b) u = rp (π.union a b) v) : ρ u = ρ v := by
  rcases (union_same hc hu hv).mp h with h | ⟨h1, h2⟩
  · exact hρ u hu v hv h
  · have ea : ∀ {x}, x < n → (rp π x = rp π a ∨ rp π x = rp π b) → ρ x = ρ a := by
      intro x hx hx'
      rcases hx' with e | e
      · exact hρ x hx a ha e
      · exact (hρ x hx b hb e).trans hab.symm
    exact (ea hu h1).trans (ea hv h2).symm

/-- A genuine merge removes exactly one class. -/
theorem classes_union (hc : Canon π n) (ha : a < n) (hb : b < n) (hne : rp π a ≠ rp π b) :
    classes (π.union a b) n + 1 = classes π n := by
  have hl : ∀ {i}, i < n → i < π.length := fun h => hc.len ▸ h
  have hA := rp_lt hc ha
  have hB := rp_lt hc hb
  have hAA := hc.idem a ha
  have hBB := hc.idem b hb
  set M := max (rp π a) (rp π b)
  have hM : M < n := by simp only [M]; omega
  have hMr : rp π M = M := by
    simp only [M]; rcases Nat.le_total (rp π a) (rp π b) with h | h
    · rw [max_eq_right h, hBB]
    · rw [max_eq_left h, hAA]
  have key : (Finset.range n).filter (fun i => rp (π.union a b) i = i) =
      ((Finset.range n).filter fun i => rp π i = i).erase M := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hi, h⟩
      rw [rp_union (hl hi)] at h
      split_ifs at h with h1
      · refine ⟨?_, hi, ?_⟩
        · simp only [M]; omega
        · rcases Nat.le_total (rp π a) (rp π b) with hab | hab
          · rw [min_eq_left hab] at h; subst h; exact hAA
          · rw [min_eq_right hab] at h; subst h; exact hBB
      · exact ⟨fun e => h1 (by subst e; simp only [M]; omega), hi, h⟩
    · rintro ⟨hne', hi, h⟩
      refine ⟨hi, ?_⟩
      rw [rp_union (hl hi)]
      split_ifs with h1
      · simp only [M] at hne'; omega
      · exact h
  unfold classes
  rw [key, Finset.card_erase_add_one]
  simp [hM, hMr]

theorem classes_le (π : Part) (n : Nat) : classes π n ≤ n := by
  unfold classes
  exact (Finset.card_filter_le _ _).trans (by simp)

end Union

/-! ## Joins -/

theorem join_cons (π : Part) (m : Nat × Nat) (S : List (Nat × Nat)) :
    join π (m :: S) = join (π.union m.1 m.2) S := rfl

/-- `join` is the join: least, coarser, merging, canonical. -/
theorem join_isJoin {n : Nat} : ∀ (S : List (Nat × Nat)) {π : Part}, Canon π n →
    (∀ m ∈ S, m.1 < n ∧ m.2 < n) → IsJoin n π S (join π S)
  | [], π, hc, _ => ⟨hc, fun _ _ _ _ h => h, by simp, fun ρ hρ _ => hρ⟩
  | m :: S, π, hc, hS => by
    have ⟨ha, hb⟩ := hS m (by simp)
    have hc' := canon_union hc ha hb
    have ih := join_isJoin S hc' (fun m' h => hS m' (by simp [h]))
    rw [join_cons]
    refine ⟨ih.canon, fun u hu v hv h => ih.coarser u hu v hv (union_coarser hc hu hv h),
      ?_, ?_⟩
    · intro m' hm'
      rcases List.mem_cons.mp hm' with e | e
      · subst e; exact ih.coarser _ ha _ hb (union_merges hc ha hb)
      · exact ih.merges m' e
    · intro α ρ hρ hρS u hu v hv h
      refine ih.least ρ ?_ (fun m' h' => hρS m' (by simp [h'])) u hu v hv h
      intro u hu v hv h
      exact union_least hc ha hb ρ hρ (hρS m (by simp)) hu hv h

/-- Joins are unique. -/
theorem IsJoin.unique {n : Nat} {π π₁ π₂ : Part} {S S' : List (Nat × Nat)}
    (h₁ : IsJoin n π S π₁) (h₂ : IsJoin n π S' π₂) (hS : ∀ m, m ∈ S ↔ m ∈ S') : π₁ = π₂ := by
  apply Canon.ext h₁.canon h₂.canon
  intro u hu v hv
  constructor
  · exact h₁.least (rp π₂) h₂.coarser (fun m hm => h₂.merges m ((hS m).mp hm)) u hu v hv
  · exact h₂.least (rp π₁) h₁.coarser (fun m hm => h₁.merges m ((hS m).mpr hm)) u hu v hv

/-- **Order independence**: the join depends only on the set of merged pairs. -/
theorem join_perm {n : Nat} {π : Part} (hc : Canon π n) {S S' : List (Nat × Nat)}
    (hn : ∀ m ∈ S, m.1 < n ∧ m.2 < n) (hS : ∀ m, m ∈ S ↔ m ∈ S') : join π S = join π S' :=
  (join_isJoin S hc hn).unique (join_isJoin S' hc (fun m h => hn m ((hS m).mpr h))) hS

/-- Each pair of `S` merges at most one class: a join of `π` has at least
`classes π n - S.length` classes. -/
theorem classes_join {n : Nat} : ∀ (S : List (Nat × Nat)) {π : Part}, Canon π n →
    (∀ m ∈ S, m.1 < n ∧ m.2 < n) → classes π n ≤ classes (join π S) n + S.length
  | [], _, _, _ => by simp [join]
  | m :: S, π, hc, hS => by
    have ⟨ha, hb⟩ := hS m (by simp)
    have ih := classes_join S (canon_union hc ha hb) (fun m' h => hS m' (by simp [h]))
    rw [join_cons, List.length_cons]
    by_cases e : rp π m.1 = rp π m.2
    · rw [union_of_same e] at ih ⊢; omega
    · have := classes_union hc ha hb e
      omega

end Diagram.Collapse
