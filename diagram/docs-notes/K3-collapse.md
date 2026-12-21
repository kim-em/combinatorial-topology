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
| `Diagram/Collapse/Chains.lean` | H's comparison data: strata, the center (`center`, `centerOK`), chains to the center (`chainsTo`), collapsed chains (`collapseChain`, Rust's `dedup_by`), label vectors (`chainLabels`), the set `chainSet`, `sameChains`, and `chainsOK` (collapsed chains are chains of the quotient). |
| `Diagram/Collapse/Check.lean` | H's typechecker on dense diagrams: `targetsOf`, `targetPoints`, `dimOK`, `hcPointOK`, `hcCheckD`, `hcCheck`; `hcCovered` (the points H compares); `filteredCheck` and `filteredCheck_sound`. |
| `Tests/Collapse/Compare.lean` | Gate (ii) on the monoid: H accepts the typed generators and composites; the counterexample `eff`; mutants for orientation and port order; coverage. |
| `Tests/Collapse/Reverse.lean`, `scripts/k3-search.py` | Gate (iii): the bounded counterexample search and a kernel-checked sample. |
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

## 4. Gate (ii): H's comparison against `LocalTyped` — fails

`hcCheck` is H's `typecheck_worker` in recursive mode, on decoded dense diagrams:
- regular slices are checked recursively;
- at every target point of every cospan the labelled collapsed chains of its minimal
  neighbourhood are compared, as a set, with those of the generator's atomic cone;
- the dimension check is H's `check_dimension`.

The minimal neighbourhood is K2's `nbhd`/`restrict`, which is H's `restrict_diagram` along
`Embedding::from_point`. As in H, the comparison is with the cone `⟦g⟧` itself, not with
`Id^{m-k}⟦g⟧`; the collapse is meant to absorb the identity directions.

**Counterexample (multiplicity).** `eff` (Tests/Collapse/Compare.lean) is `e : id x ⇒ f` with two
outputs `f f`. It is a K0-checked code and decodes. `hcCheck` accepts it and `LocalTyped` fails, both
by `decide +kernel`, which gives `gate_ii_fails`. Why it is accepted:
- `e` has a single `f` port and a single `x` port (K1 identifies the boundary `x`s), so both `f`s and
  all three `x`s of the target carry the same labels;
- the ZMap laws hold, because both composites `x → f → e` give `e`'s `x` port;
- every labelled collapsed chain of `eff` is a chain of `e`, so the set comparison forgets that
  there are two `f`s.

**Against homotopy-rs itself.** We built homotopy-core at `c51f0cd7` in a scratch copy and
assembled `eff` from `e`'s own cone: two copies of the source cospan, two copies of the singular
slice, and either labelling of the middle `x`. H's `check(true)` accepts it as well-formed, and H's
`typecheck` **rejects** it (`IllTyped`). The difference is in the labels:
- H labels the two target `x`s of `e` differently, `(Target, 0, {[r₀]})` and `(Target, 0, {[r₁]})`;
- K1 identifies them into `e`'s single port `(source, 1, [[]])`.

With H's labels (`sigH`, `eH` in Tests/Collapse/Compare.lean), our port also accepts `e` and
rejects both labellings of `eff`, so `hcCheck` agrees with H here. The counterexample therefore
shows that **H's comparison over K1's label model** does not entail `LocalTyped`. It does not show
that homotopy-rs accepts `eff`. In H, multiplicity is protected exactly as far as its labels keep
the boundary points apart. Whether H itself has a multiplicity counterexample, from coordinates
that its own `label_identifications` merges, is still open.

The replication is approximate in one place. Our dense maps store only composites that satisfy the
ZMap laws, but H's stored cone slices need not equal them. For example, H's unit-cone slice
`(Source, 0, {[r₀]})` differs from the target leg `(Source, 1, {[]})`. Our explosion uses the target
leg there.

**What is not lost.** Negative orientation on the center, on the `f`s or on the `x`s, a
mislabelled port, and swapped input ports of `m` are all rejected by H, as by K2. Orientation is
not in the chain labels, but it is caught by the orientation test at target points and by the
recursion into regular slices.

**Coverage.** H never compares the regular points of singular slices, nor singular points that are
not targets (`hcCovered`). In a K0 code these are copies of regular-slice points: regular components
and `keep` segments are identities. On `m`, `(m f);m` and the associator every such point is typed
(`pointOK`, by `#eval` for the associator). No proof is attempted, because (ii) fails anyway.

**Consequence (PLAN).** The quotient is a proposal filter that requires reference witnesses:
`filteredCheck = hcCheck && checkLocal`, with `filteredCheck_sound` from `checkLocal_iff`. A
rejection by `hcCheck` alone is a sound refutation only if the reverse implication (gate iii) holds.

## 5. Gate (iii): reverse implication and complexity — search done, no counterexample

**Bounded search** (`scripts/k3-search.py`). The space is every composite 2-cell of K1's monoid with
at most three layers of at most three atoms from `f`, `m`, `e`, and widths at most three:
- 2569 expressions, of which 2548 elaborate (the other 21 are not composable);
- plus the associator and the degenerate diagrams `weakUnit f`, `identity m`, `weakUnit m`,
  `weakUnit e`.

On every one, the K0 check, `hcCheck` and `checkLocal` all return `true`. So there is no
counterexample to `LocalTyped → hcCheck` (and none to gate (ii)) in this space. Each class is
re-checked in the kernel on a sample (`Tests/Collapse/Reverse.lean`).

**Timings** (`#eval`, our ports, not homotopy-rs). Over the 2548 composites `hcCheck` takes 51 s
in total and `checkLocal` 549 s, about 11× more. On the associator the times are 2.3 s and 127 s,
and on `weakUnit m` 0.01 s and 1.7 s. On a few tiny diagrams `hcCheck` is up to 2× slower. This is
evidence for a complexity gain, not a complexity theorem.

**Not proved.** The reverse implication in general. Its natural route is:
1. collapse is invariant under identity padding, so `chainSet (Id^{m-k} ⟦g⟧) = chainSet ⟦g⟧`;
2. normal forms that agree give equal chain sets;
3. coverage, i.e. points that H skips are typed whenever the covered ones are.

Each step depends on H's batch semantics (§3), which is not a sequence of single collapses, so (1)
needs an argument about snapshots. Until this is proved, a rejection by `hcCheck` is not a
refutation. The quotient remains a proposal filter, and every acceptance needs `checkLocal`
(`filteredCheck`).

## 6. Open

- The reverse implication (above), and a search over richer signatures: braidings, generators with
  identified boundary points other than `e`, and 3-cells with whiskering, which the `diagram%`
  elaborator does not yet support.
- Whether homotopy-rs, under its own label identifications, has a multiplicity counterexample like
  `eff` (§4).
