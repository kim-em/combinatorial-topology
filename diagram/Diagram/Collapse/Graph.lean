module

public import Diagram.Collapse.Part

/-!
# Diagram.Collapse.Graph — the collapse quotient of homotopy.io (K3, gate i)

homotopy-rs (H) collapses the fully exploded scaffold of a diagram before comparing chains
(`collapse.rs:223–329`, used by `typecheck.rs:441–524`).  This file gives that graph operation
a specification that does not mention union-find or graph mutation, an implementation, and a
checked certificate.

**Graphs.**  A `Graph H E` has nodes `0, …, n-1` with keys (coordinates, lists of heights
`H`, outermost first) and directed edges `(u, v, d)` with data `d : E`.  `EOps` reads off an
edge's comparison label (H's `Rewrite0::label`, a frame label) and whether it is *eligible*
(H: "an identity 0-rewrite", tested as `s.generator == t.generator`).

**The quotient by a partition** (`qlab`).  For a partition `π` of the nodes, the induced
labels from class `A` to class `B ≠ A` are the labels of all edges `u → v` with `u ∈ A`,
`v ∈ B`.  Edges inside one class disappear.  This is the label-set content of H's graph after
`unify`: H keeps one edge per (source, target, label) and deletes the edges inside a class,
and its collapse test reads only label sets and edge existence.

**Collapsibility** (`Collapsible`, H's docstring at `collapse.rs:213–222`).  A class edge
`A → B` may be collapsed when some eligible edge realises it, and every triangle through it
agrees label-wise: for every class `P` with edges into both `A` and `B` the two label sets are
equal, and dually for every `Q` with edges out of both.  The triangle classes range over the
**whole** graph, not only over the subproblem, exactly as in H.

**Subproblems** (H's prefix tree).  H processes the prefixes of the node keys, children before
parents.  At prefix `c` only classes all of whose members have keys starting with `c` take
part (`Internal`).  All collapsible edges are found against one snapshot of the quotient, and
only then merged (`BatchStep`).  A later merge in the same batch can invalidate the triangle
condition of an earlier one.  So a batch is **not** in general a sequence of single collapses;
`Seq` and `seqOK` state and test that stronger property separately.

**Step relation and runs.**  `BatchStep o G c π S π'`: every pair of `S` is internal to `c`
and collapsible in the quotient by `π`, and `π'` is their join (`IsJoin`, Part.lean).
`Run` chains batch steps from the discrete partition.

**Certificate** (`Cert`).  It lists every batch (prefix and merges, in snapshot classes),
every class with its representative and its star of members, every preserved incidence (each
original edge either collapses or maps to the class edge with its label), and all induced
edge labels.  `checkCert` verifies it from the graph alone, and `checkCert_sound` turns a
successful check into a `Run` with the stated classes and labels.

**Implementation** (`hcRun`).  H's loop, with its two pieces of hidden state made explicit:
* *seen edges*: H does not reconsider at a parent an edge it already tried in a child, unless
  the edge was moved by a later merge (moves create fresh edge ids).  Here this is a list of
  seen class triples `(A, B, label)`; a merge drops the triples at the removed class.
* *which class survives a merge*: `petgraph`'s union by rank, with the tie going to the
  source (`KeepRule.rank`).  This only affects which triples stay seen.
`hcCert_ok`: the certificate the implementation emits always checks, so its result is a `Run`
of the specification.  Termination: the implementation is structural, and a `Run` makes at
most `n - 1` genuine merges (`classes_join`).

Deviations from H, all recorded in `docs-notes/K3-collapse.md`: eligibility is read off any
edge realising the class edge (H reads the one surviving edge, which differs only if two
parallel edges with equal labels disagree on eligibility); the prefix order and the merge
order inside a batch are explicit inputs, not `petgraph`'s `Topo` and edge-index order.
-/

@[expose] public section

namespace Diagram.Collapse

variable {H E Λ : Type} [DecidableEq H] [DecidableEq Λ]

/-- A finite directed multigraph: node `i` has key `keys[i]`; edges are `(source, target, data)`. -/
structure Graph (H E : Type) where
  keys : List (List H)
  edges : List (Nat × Nat × E)

/-- Edge operations: the comparison label and eligibility for collapse. -/
structure EOps (E Λ : Type) where
  lab : E → Λ
  elig : E → Bool

namespace Graph

/-- The number of nodes. -/
def size (G : Graph H E) : Nat := G.keys.length

/-- The key of a node. -/
def key (G : Graph H E) (i : Nat) : List H := G.keys.getD i []

/-- Edges have endpoints among the nodes. -/
def WF (G : Graph H E) : Prop := ∀ e ∈ G.edges, e.1 < G.size ∧ e.2.1 < G.size

instance (G : Graph H E) : Decidable G.WF := by unfold WF; infer_instance

end Graph

variable (o : EOps E Λ) (G : Graph H E)

/-! ## The quotient -/

/-- The induced labels from class `A` to class `B` (empty when `A = B`). -/
def qlab (π : Part) (A B : Nat) : List Λ :=
  if A = B then [] else
    (G.edges.filter fun e => rp π e.1 == A && rp π e.2.1 == B).map fun e => o.lab e.2.2

/-- Equality of label sets. -/
def SameL (l₁ l₂ : List Λ) : Prop := ∀ x, x ∈ l₁ ↔ x ∈ l₂

/-- Boolean equality of label sets. -/
def sameL (l₁ l₂ : List Λ) : Bool := l₁.all (· ∈ l₂) && l₂.all (· ∈ l₁)

theorem sameL_iff (l₁ l₂ : List Λ) : sameL l₁ l₂ = true ↔ SameL l₁ l₂ := by
  simp only [sameL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, SameL]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

/-- **Collapsibility** of the class edge `A → B` in the quotient by `π`. -/
structure Collapsible (π : Part) (A B : Nat) : Prop where
  ne : A ≠ B
  elig : ∃ e ∈ G.edges, rp π e.1 = A ∧ rp π e.2.1 = B ∧ o.elig e.2.2 = true
  pred : ∀ P, qlab o G π P A ≠ [] → qlab o G π P B ≠ [] → SameL (qlab o G π P A) (qlab o G π P B)
  succ : ∀ Q, qlab o G π B Q ≠ [] → qlab o G π A Q ≠ [] → SameL (qlab o G π B Q) (qlab o G π A Q)

/-- The classes that occur as sources of edges (the only ones with outgoing class edges). -/
def srcClasses (π : Part) : List Nat := G.edges.map fun e => rp π e.1

/-- The classes that occur as targets of edges. -/
def tgtClasses (π : Part) : List Nat := G.edges.map fun e => rp π e.2.1

/-- The collapse test, as a Boolean. -/
def collapsible (π : Part) (A B : Nat) : Bool :=
  A != B &&
  G.edges.any (fun e => rp π e.1 == A && rp π e.2.1 == B && o.elig e.2.2) &&
  (srcClasses G π).all (fun P => (qlab o G π P A).isEmpty || (qlab o G π P B).isEmpty ||
    sameL (qlab o G π P A) (qlab o G π P B)) &&
  (tgtClasses G π).all (fun Q => (qlab o G π B Q).isEmpty || (qlab o G π A Q).isEmpty ||
    sameL (qlab o G π B Q) (qlab o G π A Q))

omit [DecidableEq H] [DecidableEq Λ] in
theorem qlab_ne_nil {π : Part} {A B : Nat} (h : qlab o G π A B ≠ []) :
    ∃ e ∈ G.edges, rp π e.1 = A ∧ rp π e.2.1 = B := by
  unfold qlab at h
  split_ifs at h
  · exact absurd rfl h
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨e, ⟨he, h1, h2⟩, _⟩ := hx
    exact ⟨e, he, h1, h2⟩

omit [DecidableEq H] in
theorem collapsible_iff (π : Part) (A B : Nat) :
    collapsible o G π A B = true ↔ Collapsible o G π A B := by
  unfold collapsible
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, sameL_iff]
  constructor
  · rintro ⟨⟨⟨hne, ⟨e, he, ⟨h1, h2⟩, h3⟩⟩, hp⟩, hq⟩
    refine ⟨hne, ⟨e, he, h1, h2, h3⟩, fun P h₁ h₂ => ?_, fun Q h₁ h₂ => ?_⟩
    · obtain ⟨e, he, h, _⟩ := qlab_ne_nil o G h₁
      rcases hp P (List.mem_map.mpr ⟨e, he, h⟩) with (h | h) | h
      exacts [absurd h h₁, absurd h h₂, h]
    · obtain ⟨e, he, _, h⟩ := qlab_ne_nil o G h₁
      rcases hq Q (List.mem_map.mpr ⟨e, he, h⟩) with (h | h) | h
      exacts [absurd h h₁, absurd h h₂, h]
  · rintro ⟨hne, ⟨e, he, h1, h2, h3⟩, hp, hq⟩
    refine ⟨⟨⟨hne, e, he, ⟨h1, h2⟩, h3⟩, fun P _ => ?_⟩, fun Q _ => ?_⟩
    · by_cases a : qlab o G π P A = [] <;> by_cases b : qlab o G π P B = [] <;> simp_all
    · by_cases a : qlab o G π B Q = [] <;> by_cases b : qlab o G π A Q = [] <;> simp_all

/-! ## Subproblems and steps -/

/-- Every member of class `A` has a key starting with `c`. -/
def Internal (π : Part) (c : List H) (A : Nat) : Prop :=
  ∀ i < G.size, rp π i = A → c <+: G.key i

/-- `Internal` as a Boolean. -/
def internal (π : Part) (c : List H) (A : Nat) : Bool :=
  (List.range G.size).all fun i => rp π i != A || c.isPrefixOf (G.key i)

theorem internal_iff (π : Part) (c : List H) (A : Nat) :
    internal G π c A = true ↔ Internal G π c A := by
  simp only [internal, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.isPrefixOf_iff_prefix, Internal]
  exact ⟨fun h i hi e => (h i hi).resolve_left (not_not.mpr e),
    fun h i hi => by by_cases e : rp π i = A <;> simp [e, h i hi]⟩

/-- **A batch step** at prefix `c`: every merged pair is a pair of classes internal to `c`,
collapsible in the quotient by `π` (one snapshot for the whole batch), and `π'` is the join. -/
structure BatchStep (c : List H) (π : Part) (S : List (Nat × Nat)) (π' : Part) : Prop where
  pairs : ∀ m ∈ S, rp π m.1 = m.1 ∧ rp π m.2 = m.2 ∧ m.1 < G.size ∧ m.2 < G.size ∧
    Internal G π c m.1 ∧ Internal G π c m.2 ∧ Collapsible o G π m.1 m.2
  join : IsJoin G.size π S π'

/-- A batch of a run: its prefix and its merges, in the classes of the snapshot. -/
structure Batch (H : Type) where
  pre : List H
  merges : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- **Runs**: chains of batch steps. -/
inductive Run : Part → List (Batch H) → Part → Prop
  | nil (π : Part) : Run π [] π
  | cons {π π' π'' : Part} {b : Batch H} {bs : List (Batch H)} :
      BatchStep o G b.pre π b.merges π' → Run π' bs π'' → Run π (b :: bs) π''

/-- The **single-step** relation: one collapse, then the join of that one pair. -/
def Step (c : List H) (π : Part) (m : Nat × Nat) (π' : Part) : Prop :=
  BatchStep o G c π [m] π'

/-- A batch is *sequential* when its merges are, in order, single steps. -/
def Seq (c : List H) : Part → List (Nat × Nat) → Prop
  | _, [] => True
  | π, m :: S => Step o G c π (rp π m.1, rp π m.2) (π.union m.1 m.2) ∧ Seq c (π.union m.1 m.2) S

/-! ## Checking a batch -/

/-- Check one batch against the snapshot `π`. -/
def batchOK (π : Part) (b : Batch H) : Bool :=
  b.merges.all fun m => rp π m.1 == m.1 && rp π m.2 == m.2 && decide (m.1 < G.size) &&
    decide (m.2 < G.size) && internal G π b.pre m.1 && internal G π b.pre m.2 &&
    collapsible o G π m.1 m.2

/-- Check a sequence of batches; the final partition, or `none`. -/
def runBatches : Part → List (Batch H) → Option Part
  | π, [] => some π
  | π, b :: bs => if batchOK o G π b then runBatches (join π b.merges) bs else none

theorem batchOK_step {π : Part} (hc : Canon π G.size) {b : Batch H} (h : batchOK o G π b = true) :
    BatchStep o G b.pre π b.merges (join π b.merges) := by
  simp only [batchOK, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    internal_iff, collapsible_iff] at h
  refine ⟨fun m hm => ?_, join_isJoin _ hc fun m hm => ⟨(h m hm).1.1.1.1.2, (h m hm).1.1.1.2⟩⟩
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h m hm
  exact ⟨a, b, c, d, e, f, g⟩

theorem runBatches_sound : ∀ {π : Part} (bs : List (Batch H)) {π' : Part}, Canon π G.size →
    runBatches o G π bs = some π' → Run o G π bs π' ∧ Canon π' G.size
  | π, [], π', hc, h => by cases h; exact ⟨.nil π, hc⟩
  | π, b :: bs, π', hc, h => by
    unfold runBatches at h
    split_ifs at h with hb
    have st := batchOK_step o G hc hb
    have ih := runBatches_sound bs st.join.canon h
    exact ⟨.cons st ih.1, ih.2⟩

/-- Check that a batch is sequential. -/
def seqOK (c : List H) : Part → List (Nat × Nat) → Bool
  | _, [] => true
  | π, m :: S =>
    let A := rp π m.1
    let B := rp π m.2
    decide (A < G.size) && decide (B < G.size) && internal G π c A && internal G π c B &&
      collapsible o G π A B && seqOK c (π.union m.1 m.2) S

theorem rp_rp_of_canon {π : Part} {n i : Nat} (hc : Canon π n) (hi : i < n) :
    rp π (rp π i) = rp π i := hc.idem i hi

theorem join_union {π : Part} {n a b : Nat} (hc : Canon π n) (ha : a < n) (hb : b < n) :
    join π [(rp π a, rp π b)] = π.union a b := by
  simp only [join, List.foldl_cons, List.foldl_nil]
  unfold Part.union
  rw [hc.idem a ha, hc.idem b hb]

theorem seqOK_sound (c : List H) : ∀ {π : Part} (S : List (Nat × Nat)), Canon π G.size →
    (∀ m ∈ S, m.1 < G.size ∧ m.2 < G.size) → seqOK o G c π S = true → Seq o G c π S
  | _, [], _, _, _ => trivial
  | π, m :: S, hc, hS, h => by
    simp only [seqOK, Bool.and_eq_true, decide_eq_true_eq, internal_iff, collapsible_iff] at h
    obtain ⟨⟨⟨⟨⟨hA, hB⟩, iA⟩, iB⟩, cAB⟩, hrest⟩ := h
    have ⟨ha, hb⟩ := hS m (by simp)
    have hj := join_isJoin [(rp π m.1, rp π m.2)] hc (by simp [hA, hB])
    rw [join_union hc ha hb] at hj
    refine ⟨⟨fun m' hm' => ?_, hj⟩,
      seqOK_sound c S (canon_union hc ha hb) (fun m' h => hS m' (by simp [h])) hrest⟩
    simp only [List.mem_singleton] at hm'
    subst hm'
    exact ⟨hc.idem _ ha, hc.idem _ hb, hA, hB, iA, iB, cAB⟩

/-! ## Certificates -/

/-- **A quotient certificate**: the batches with their merges, every class with its
representative and star, every original edge's image (`none` if it collapses, else the class
edge), and every induced class edge with all its labels. -/
structure Cert (H Λ : Type) where
  batches : List (Batch H)
  stars : List (Nat × List Nat)
  incid : List (Option (Nat × Nat))
  qedges : List (Nat × Nat × List Λ)
  deriving Repr

/-- The stars of a partition: each representative with its members, in order. -/
def starsOf (n : Nat) (π : Part) : List (Nat × List Nat) :=
  ((List.range n).filter fun i => rp π i == i).map fun r => (r, (List.range n).filter fun i => rp π i == r)

/-- The image of each original edge. -/
def incidOf (π : Part) : List (Option (Nat × Nat)) :=
  G.edges.map fun e => if rp π e.1 = rp π e.2.1 then none else some (rp π e.1, rp π e.2.1)

/-- All class edges with their induced labels (deduplicated), in edge order. -/
def qedgesOf (π : Part) : List (Nat × Nat × List Λ) :=
  ((G.edges.filterMap fun e =>
      if rp π e.1 = rp π e.2.1 then none else some (rp π e.1, rp π e.2.1)).dedup).map
    fun p => (p.1, p.2, (qlab o G π p.1 p.2).dedup)

/-- Re-expand the stars: they cover every node exactly once, and each node's representative
is the representative of its star (which lies in it). -/
def starsOK (n : Nat) (π : Part) (st : List (Nat × List Nat)) : Bool :=
  (List.range n).all (fun i => (st.filter fun s => i ∈ s.2).length == 1) &&
  st.all (fun s => s.1 ∈ s.2 && s.2.all fun i => decide (i < n) && rp π i == s.1)

/-- Every original edge is preserved by its listed image. -/
def incidOK (π : Part) (inc : List (Option (Nat × Nat))) : Bool :=
  inc.length == G.edges.length &&
  (G.edges.zip inc).all fun (e, im) => match im with
    | none => rp π e.1 == rp π e.2.1
    | some (A, B) => rp π e.1 == A && rp π e.2.1 == B && A != B

/-- The listed class edges are exactly the induced ones, each with all its labels. -/
def qedgesOK (π : Part) (qe : List (Nat × Nat × List Λ)) : Bool :=
  qe.all (fun q => q.1 != q.2.1 && sameL q.2.2 (qlab o G π q.1 q.2.1) && !q.2.2.isEmpty) &&
  G.edges.all fun e => rp π e.1 == rp π e.2.1 || qe.any fun q => q.1 == rp π e.1 && q.2.1 == rp π e.2.1

/-- **The certificate checker.**  Replays the batches against the graph, then checks the stars,
incidences and induced labels against the final partition. -/
def checkCert (c : Cert H Λ) : Bool :=
  G.edges.all (fun e => decide (e.1 < G.size) && decide (e.2.1 < G.size)) &&
  match runBatches o G (Part.discrete G.size) c.batches with
  | some π => starsOK G.size π c.stars && incidOK G π c.incid && qedgesOK o G π c.qedges
  | none => false

/-- What a checked certificate guarantees about its final partition. -/
structure CertSpec (c : Cert H Λ) (π : Part) : Prop where
  run : Run o G (Part.discrete G.size) c.batches π
  canon : Canon π G.size
  stars : ∀ i < G.size, ∃ s ∈ c.stars, i ∈ s.2 ∧ rp π i = s.1 ∧ ∀ s' ∈ c.stars, i ∈ s'.2 → s' = s
  rep_mem : ∀ s ∈ c.stars, s.1 ∈ s.2
  incid : c.incid.length = G.edges.length ∧ ∀ k (hk : k < G.edges.length) (hk' : k < c.incid.length),
    (c.incid[k] = none ↔ rp π G.edges[k].1 = rp π G.edges[k].2.1) ∧
    ∀ A B, c.incid[k] = some (A, B) → rp π G.edges[k].1 = A ∧ rp π G.edges[k].2.1 = B
  qedges : (∀ q ∈ c.qedges, q.1 ≠ q.2.1 ∧ q.2.2 ≠ [] ∧ SameL q.2.2 (qlab o G π q.1 q.2.1)) ∧
    ∀ e ∈ G.edges, rp π e.1 ≠ rp π e.2.1 → ∃ q ∈ c.qedges, q.1 = rp π e.1 ∧ q.2.1 = rp π e.2.1

theorem length_filter_eq_one {α : Type} {p : α → Bool} {l : List α} (h : (l.filter p).length = 1) :
    ∃ x ∈ l, p x = true ∧ ∀ y ∈ l, p y = true → y = x ∨ False := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
  have hm : x ∈ l.filter p := by rw [hx]; simp
  refine ⟨x, (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2, fun y hy hpy => Or.inl ?_⟩
  have : y ∈ l.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
  rw [hx] at this; simpa using this

/-- **Soundness of the certificate checker.** -/
theorem checkCert_sound (c : Cert H Λ) (h : checkCert o G c = true) :
    ∃ π, runBatches o G (Part.discrete G.size) c.batches = some π ∧ CertSpec o G c π := by
  unfold checkCert at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i π hπ
    obtain ⟨hrun, hcan⟩ := runBatches_sound o G c.batches (canon_discrete _) hπ
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hs, hi⟩, hq⟩ := h
    refine ⟨π, hπ, hrun, hcan, ?_, ?_, ?_, ?_⟩
    · intro i hi'
      simp only [starsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
        decide_eq_true_eq] at hs
      obtain ⟨x, hx, hpx, hu⟩ := length_filter_eq_one (hs.1 i hi')
      simp only [decide_eq_true_eq] at hpx
      have := (hs.2 x hx).2 i hpx
      refine ⟨x, hx, hpx, this.2, fun s' hs' hi'' => ?_⟩
      rcases hu s' hs' (by simpa using hi'') with e | e
      · exact e
      · exact e.elim
    · intro s hs'
      simp only [starsOK, Bool.and_eq_true, List.all_eq_true] at hs
      exact of_decide_eq_true (hs.2 s hs').1
    · simp only [incidOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
      refine ⟨hi.1, fun k hk hk' => ?_⟩
      have hz : (G.edges[k], c.incid[k]) ∈ G.edges.zip c.incid := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp [hk, hk'], by simp⟩
      have := hi.2 _ hz
      revert this
      rcases c.incid[k] with _ | ⟨A, B⟩
      · simp
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, reduceCtorEq, false_iff,
          Option.some.injEq, Prod.mk.injEq]
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨by rw [h1, h2]; exact h3, fun A' B' e => by rw [← e.1, ← e.2]; exact ⟨h1, h2⟩⟩
    · simp only [qedgesOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true, sameL_iff] at hq
      refine ⟨fun q hq' => ⟨(hq.1 q hq').1.1, (hq.1 q hq').2, (hq.1 q hq').1.2⟩, fun e he hne => ?_⟩
      rcases hq.2 e he with e' | ⟨q, hq', h1, h2⟩
      · exact absurd e' hne
      · exact ⟨q, hq', h1, h2⟩
  · exact absurd h (by simp)

/-! ## The implementation -/

/-- Which class survives a merge (only the seen-edge bookkeeping depends on it). -/
inductive KeepRule where
  /-- `petgraph`'s union by rank, ties to the source class (H). -/
  | rank
  /-- Always the source class. -/
  | src
  /-- Always the target class. -/
  | tgt
  deriving DecidableEq, Repr

/-- The state of H's loop: the partition, the rank of each class (indexed by node) and the
seen class edges. -/
structure HCState (Λ : Type) where
  π : Part
  rank : List Nat
  seen : List (Nat × Nat × Λ)

/-- The candidate class edges at prefix `c`: internal, not yet seen, in edge order. -/
def candidates (st : HCState Λ) (c : List H) : List (Nat × Nat × Λ) :=
  (G.edges.filterMap fun e =>
    let A := rp st.π e.1
    let B := rp st.π e.2.1
    if A ≠ B ∧ internal G st.π c A ∧ internal G st.π c B ∧ (A, B, o.lab e.2.2) ∉ st.seen then
      some (A, B, o.lab e.2.2) else none).dedup

/-- One merge of H's `unify` (classes `a`, `b` of the current partition). -/
def unify (k : KeepRule) (st : HCState Λ) (a b : Nat) : HCState Λ :=
  let p := rp st.π a
  let q := rp st.π b
  if p = q then st else
  let rk := fun i => st.rank.getD i 0
  let (keep, remove, r) := match k with
    | .rank => if rk p < rk q then (q, p, rk q) else if rk q < rk p then (p, q, rk p)
      else (p, q, rk p + 1)
    | .src => (p, q, 0)
    | .tgt => (q, p, 0)
  let m := min p q
  let rn := fun x => if x = keep then m else x
  { π := st.π.union a b
    rank := st.rank.set m r
    seen := (st.seen.filter fun t => t.1 ≠ remove ∧ t.2.1 ≠ remove).map fun t => (rn t.1, rn t.2.1, t.2.2) }

/-- One subproblem: find the collapsible candidates against the snapshot, mark all candidates
seen, merge.  Returns the new state and the merged pairs (snapshot classes). -/
def subproblem (k : KeepRule) (st : HCState Λ) (c : List H) : HCState Λ × List (Nat × Nat) :=
  let cand := candidates o G st c
  let S := ((cand.filter fun t => collapsible o G st.π t.1 t.2.1).map fun t => (t.1, t.2.1))
  let st₁ : HCState Λ := { st with seen := st.seen ++ cand }
  (S.foldl (fun s m => unify k s m.1 m.2) st₁, S)

/-- H's loop over a schedule of prefixes, emitting the batches. -/
def hcLoop (k : KeepRule) : HCState Λ → List (List H) → HCState Λ × List (Batch H)
  | st, [] => (st, [])
  | st, c :: cs =>
    let (st', S) := subproblem o G k st c
    let (st'', bs) := hcLoop k st' cs
    (st'', ⟨c, S⟩ :: bs)

/-- H's schedule: the proper prefixes of the keys, longest first, in order of appearance. -/
def hcSchedule : List (List H) :=
  let d := (G.keys.map List.length).foldl max 0
  ((List.range d).reverse.map fun l => (G.keys.map fun k => k.take l).dedup).flatten

/-- The initial state. -/
def HCState.init (n : Nat) : HCState Λ := ⟨Part.discrete n, List.replicate n 0, []⟩

/-- **The collapse** (implementation): final state and batches. -/
def hcRun (k : KeepRule := .rank) (sched : List (List H) := hcSchedule G) :
    HCState Λ × List (Batch H) :=
  hcLoop o G k (HCState.init G.size) sched

/-- The certificate emitted by the implementation. -/
def hcCert (k : KeepRule := .rank) (sched : List (List H) := hcSchedule G) : Cert H Λ :=
  let (st, bs) := hcRun o G k sched
  { batches := bs, stars := starsOf G.size st.π, incid := incidOf G st.π, qedges := qedgesOf o G st.π }

/-! ## The implementation meets the specification -/

omit [DecidableEq Λ] in
theorem unify_π (k : KeepRule) (st : HCState Λ) (a b : Nat) :
    (unify k st a b).π = st.π.union a b := by
  by_cases h : rp st.π a = rp st.π b
  · simp [unify, h, union_of_same h]
  · simp [unify, h]

omit [DecidableEq Λ] in
theorem foldl_unify_π (k : KeepRule) : ∀ (S : List (Nat × Nat)) (st : HCState Λ),
    (S.foldl (fun s m => unify k s m.1 m.2) st).π = join st.π S
  | [], _ => rfl
  | m :: S, st => by
    simp only [List.foldl_cons]
    rw [foldl_unify_π k S, unify_π]; rfl

theorem candidates_spec {st : HCState Λ} {c : List H} {t : Nat × Nat × Λ}
    (ht : t ∈ candidates o G st c) :
    ∃ e ∈ G.edges, rp st.π e.1 = t.1 ∧ rp st.π e.2.1 = t.2.1 ∧ internal G st.π c t.1 = true ∧
      internal G st.π c t.2.1 = true := by
  unfold candidates at ht
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp (List.mem_dedup.mp ht)
  simp only at h
  split_ifs at h with hh
  cases h
  exact ⟨e, he, rfl, rfl, hh.2.1, hh.2.2.1⟩

theorem subproblem_batch {k : KeepRule} {st : HCState Λ} (hc : Canon st.π G.size) (hG : G.WF)
    (c : List H) :
    batchOK o G st.π ⟨c, (subproblem o G k st c).2⟩ = true ∧
      (subproblem o G k st c).1.π = join st.π (subproblem o G k st c).2 := by
  refine ⟨?_, by simp only [subproblem]; rw [foldl_unify_π]⟩
  simp only [batchOK, subproblem, List.all_eq_true, List.mem_map, List.mem_filter]
  rintro m ⟨t, ⟨ht, hcol⟩, rfl⟩
  obtain ⟨e, he, h1, h2, i1, i2⟩ := candidates_spec o G ht
  have ⟨hu, hv⟩ := hG e he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, i1, i2, hcol, and_true]
  rw [← h1, ← h2]
  exact ⟨⟨⟨hc.idem _ hu, hc.idem _ hv⟩, rp_lt hc hu⟩, rp_lt hc hv⟩

theorem hcLoop_run {k : KeepRule} (hG : G.WF) : ∀ (sched : List (List H)) (st : HCState Λ),
    Canon st.π G.size → runBatches o G st.π (hcLoop o G k st sched).2 = some (hcLoop o G k st sched).1.π
  | [], st, _ => rfl
  | c :: cs, st, hc => by
    have ⟨hb, hπ⟩ := subproblem_batch o G (k := k) hc hG c
    have hc' : Canon (subproblem o G k st c).1.π G.size := by
      rw [hπ]; exact (batchOK_step o G hc hb).join.canon
    have ih := hcLoop_run (k := k) hG cs _ hc'
    simp only [hcLoop, runBatches, hb, ite_true]
    rw [← hπ]; exact ih

theorem starsOK_starsOf {n : Nat} {π : Part} (hc : Canon π n) : starsOK n π (starsOf n π) = true := by
  simp only [starsOK, starsOf, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_map,
    List.mem_filter, beq_iff_eq, forall_exists_index, and_imp]
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [List.filter_map, List.length_map, List.filter_filter]
    have e : (fun r => (decide (i ∈ (r, (List.range n).filter fun j => rp π j == r).2) &&
        (rp π r == r))) = (· == rp π i) := by
      funext r
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      by_cases h : rp π i = r
      · subst h; simp [hi, hc.idem i hi]
      · simp [h, Ne.symm h]
    simp only [Function.comp_def] at e ⊢
    rw [e, List.filter_beq, List.length_replicate,
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr (rp_lt hc hi))]
  · rintro s r hr hrr rfl
    refine ⟨?_, fun i hi => ?_⟩
    · simp [List.mem_filter, hr, hrr]
    · simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hi
      simp [hi.1, hi.2]

omit [DecidableEq H] in
theorem incidOK_incidOf (π : Part) : incidOK G π (incidOf G π) = true := by
  simp only [incidOK, incidOf, List.length_map, beq_self_eq_true, Bool.true_and,
    List.all_eq_true]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_zip, List.length_map, min_self] at hk
  simp only [List.getElem_zip, List.getElem_map]
  split_ifs with h <;> simp [h]

omit [DecidableEq H] in
theorem qedgesOK_qedgesOf (π : Part) : qedgesOK o G π (qedgesOf o G π) = true := by
  simp only [qedgesOK, qedgesOf, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    List.mem_dedup, List.mem_filterMap, forall_exists_index, and_imp, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, fun e he => ?_⟩
  · rintro q p e he hp rfl
    split_ifs at hp with h
    cases hp
    simp only [bne_iff_ne, ne_eq, h, not_false_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, ne_eq, List.dedup_eq_nil]
    refine ⟨⟨trivial, (sameL_iff _ _).mpr fun x => List.mem_dedup⟩, ?_⟩
    intro hn
    have : o.lab e.2.2 ∈ qlab o G π (rp π e.1) (rp π e.2.1) := by
      unfold qlab; simp only [h, ite_false]
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩
    rw [hn] at this; simp at this
  · by_cases h : rp π e.1 = rp π e.2.1
    · exact Or.inl h
    · refine Or.inr ⟨_, ⟨(rp π e.1, rp π e.2.1), ⟨e, he, by simp [h]⟩, rfl⟩, rfl, rfl⟩

/-- **The implementation is certified**: its certificate always checks, on every well-formed
graph, for every keep rule and every schedule. -/
theorem hcCert_ok (k : KeepRule) (sched : List (List H)) (hG : G.WF) :
    checkCert o G (hcCert o G k sched) = true := by
  have hrun := hcLoop_run o G (k := k) hG sched (HCState.init G.size) (canon_discrete _)
  have hcan := (runBatches_sound o G _ (canon_discrete _) hrun).2
  unfold checkCert hcCert hcRun
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun e he => hG e he, ?_⟩
  simp only [HCState.init] at hrun hcan ⊢
  rw [hrun]
  simp only [Bool.and_eq_true]
  exact ⟨⟨starsOK_starsOf hcan, incidOK_incidOf G _⟩, qedgesOK_qedgesOf o G _⟩

/-- The implementation's final partition is a `Run` of the specification. -/
theorem hcRun_spec (k : KeepRule) (sched : List (List H)) (hG : G.WF) :
    Run o G (Part.discrete G.size) (hcRun o G k sched).2 (hcRun o G k sched).1.π ∧
      Canon (hcRun o G k sched).1.π G.size :=
  runBatches_sound o G _ (canon_discrete _)
    (hcLoop_run o G (k := k) hG sched (HCState.init G.size) (canon_discrete _))

/-! ## Termination -/

omit [DecidableEq H] [DecidableEq Λ] in
/-- A run makes at most `n - 1` genuine merges: the number of classes drops by at most the
number of listed merges, and never below one on a non-empty graph. -/
theorem Run.classes {π π' : Part} {bs : List (Batch H)} (r : Run o G π bs π')
    (hc : Canon π G.size) :
    classes π G.size ≤ classes π' G.size + (bs.map fun b => b.merges.length).sum := by
  induction r with
  | nil => simp
  | @cons π₀ π₁ π₂ b bs st _ ih =>
    have e := st.join.unique (join_isJoin b.merges hc fun m hm =>
      ⟨(st.pairs m hm).2.2.1, (st.pairs m hm).2.2.2.1⟩) (fun _ => Iff.rfl)
    have h1 := classes_join b.merges hc fun m hm =>
      ⟨(st.pairs m hm).2.2.1, (st.pairs m hm).2.2.2.1⟩
    rw [← e] at h1
    have := ih st.join.canon
    simp only [List.map_cons, List.sum_cons]
    omega

end Diagram.Collapse
