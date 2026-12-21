# K3: collapse verification

PLAN §7.3 K3. Builds on K2 (the label level `labLevel`, decoding to dense `Zⁿ`, minimal
neighbourhoods, `LocalTyped`). Sources: homotopy-rs (H) at `c51f0cd7`, `collapse.rs:213–329`,
`scaffold.rs:199–391`, `typecheck.rs:67–153, 168–219, 441–520`.

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Collapse/Part.lean` | Partitions by least representatives (`Canon`), `Part.union`, `join`. `join_isJoin`: the fold is the least partition coarser than `π` merging the pairs (`IsJoin`). `join_perm`: order independence. `classes_union`, `classes_join`: a genuine merge removes exactly one class. |
| `Diagram/Collapse/Graph.lean` | Graphs; the quotient labels `qlab`; `Collapsible` (Prop) and `collapsible` (Bool, `collapsible_iff`); `Internal`; `BatchStep`, `Run`, `Step`, `Seq`; the certificate `Cert` and `checkCert`, `checkCert_sound`; the implementation `hcRun`/`hcCert` and `hcCert_ok`, `hcRun_spec`; `Run.classes`. |
| `Diagram/Collapse/Explode.lean` | The open explosion of dense diagrams over any level (`explode`, `explodeAll`, `explodeD`) and the graph over the label level (`graphOf`, `labOps`). |
| `Tests/Collapse/Quotient.lean` | Kernel checks on K1's monoid: certificates of `m`, `(m f);m`, `f m`; rejected certificates; the non-sequential batch and the non-confluence of single steps on `e`; independence of keep rule and sibling order. |

## 2. The specification (gate i)

H's docstring (`collapse.rs:213`): reduce the graph along the collapsibility relation; an edge is
collapsible when it is an identity 0-rewrite and all composable triangles through it agree
label-wise in the other two components. The code adds the prefix-tree subproblems and a snapshot.
The specification below is stated on partitions of the nodes of the original graph only.

- **Quotient.** For a partition `π`, the class edge `A → B` (`A ≠ B`) carries the labels of all
  original edges from `A` to `B` (`qlab`). Edges inside a class disappear. This is exactly the
  label-set content of H's mutable graph after `unify`. `unify` moves each edge of the removed
  node to the kept node unless an edge with the same label is already there, and deletes the edges
  between the two. H's test reads only label sets (`label_set`) and edge existence (`find_edge`).
- **Collapsible** `A → B`: some eligible original edge realises it (H: `s.generator ==
  t.generator`, the identity test), and for every class `P` with edges into both `A` and `B`, the
  label sets `P → A` and `P → B` are equal, and dually for every common successor. The triangle
  classes range over the whole graph, as in H (`neighbors_directed` is not restricted to the
  subproblem).
- **Subproblems.** H walks the prefix tree of the keys, children before parents. At prefix `c`
  only classes all of whose members have keys extending `c` take part (`Internal`).
- **Batch step** (`BatchStep c π S π'`): every pair in `S` is a pair of classes of `π`, internal
  to `c`, collapsible against the snapshot `π`, and `π'` is the join (`IsJoin`, without reference
  to any fold). **Run**: a chain of batch steps from the discrete partition.
- **Single step** (`Step`): a batch of one pair. **Sequential batch** (`Seq`): its merges are
  single steps one after the other.

**Certificate** (`Cert`): the batches (prefix and merges in snapshot classes), the stars (each
representative with all its members), the image of every original edge (collapsed, or the class
edge it maps to), and every induced class edge with all its labels. `checkCert` replays the batches
from the graph alone (each merge rechecked against its snapshot), then re-expands the stars (every
node in exactly one star, whose representative is its class), checks every incidence, and checks
that the listed class edges are exactly the induced ones with exactly their labels.
`checkCert_sound` gives a `Run` and these facts (`CertSpec`).

## 3. The implementation and what is proved

`hcRun` is H's loop. It has two pieces of hidden state, made explicit here:

- **Seen edges.** H's parent subproblem skips edges already tried in a child (`seen_edges`),
  except edges moved by a later `unify`. A move removes the edge and adds a fresh one, and the
  removal is filtered out of `seen_edges`. This is a list of seen class triples
  `(A, B, label)`. A merge drops the triples at the removed class and renames those at the kept
  one. One check: an edge seen in a finished sibling cannot be removed by a later merge, because
  merges only touch edges at nodes of the current subproblem. So the global list is exact.
- **Which class survives.** `petgraph`'s union by rank with ties to the source (`KeepRule.rank`).
  `KeepRule.src` and `.tgt` are there for testing. Only the seen-edge bookkeeping depends on it.

Proved, with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- `hcCert_ok`: on every well-formed graph, for every keep rule and every schedule, the emitted
  certificate checks. `hcRun_spec`: the result is a `Run` of the specification.
- `checkCert_sound`: a checked certificate is a `Run` with the listed stars, incidences and
  induced labels.
- **Order independence within a batch**: `join_isJoin` and `IsJoin.unique` (`join_perm`). The
  result of a batch depends only on the set of merged pairs.
- **Termination**: the implementation is structural. `classes_union`: a genuine merge removes
  exactly one class. `Run.classes`: a run removes at most as many classes as it lists merges. So
  every run has at most `n - 1` genuine merges, and the single-step relation terminates.

Tested by `decide +kernel` (`Tests/Collapse/Quotient.lean`):

- **H's batches are not sequential.** On `e`'s graph the last batch has four snapshot merges
  `(0,1) (0,3) (4,1) (6,3)`, which join the five `x` points. After `4` has joined, `6 → 3` is no
  longer collapsible: `4 → 5` and `6 → 5` are the source port and the target port of `f`. So H's
  quotient is **not** the result of any sequence of single collapses.
- **Single steps are not confluent.** The orders `(0,1) (0,3) (4,1)` and `(0,1) (0,3) (6,3)` both
  consist of valid single steps and stop at different terminal partitions. Order independence holds
  for the batch semantics and fails for the single-step relation. H claims no order independence,
  and its snapshot makes the result well-defined.
- Keep rule and sibling order make no difference on `m`, `e` and `f m` (`keepIndep`,
  `schedIndep`). By `#eval`, the same holds on `(m f);m` and on the associator 3-cell. On all of
  these the result is terminal: no collapsible class edge is left.
- The associator's certificate (59 nodes, 226 edges) is beyond kernel reduction (deterministic
  timeout). `hcCert_ok` covers it.

**Deviations from H.**

- Eligibility is read off any original edge that realises the class edge. H reads the one surviving
  edge, so the two differ only when two parallel edges with equal frame labels disagree on
  eligibility.
- The prefix order and the merge order inside a batch are inputs: by default, longest prefixes
  first in order of appearance, and merges in edge order. H uses `petgraph`'s `Topo` and
  edge-index order.
- Union by rank is modelled from `petgraph`'s documented behaviour (smaller rank below larger, ties
  to the first argument). No `petgraph` source was available offline.

## 4. Open

- Gate (ii): H's comparison of collapsed chains against K2's `LocalTyped`, including coverage.
- Gate (iii): the reverse implication and the complexity gain, only after a bounded
  counterexample search.
