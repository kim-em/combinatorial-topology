# K1: the internal language

PLAN §7 K1, §8.1 (internal mode). Builds on K0 (`Diagram/Core`, `Diagram/Theory/Shape`) and
T0's single template registry.

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Internal/Explode.lean` | Point/edge explosion of a code (the identity and step edges used to compute labels). |
| `Diagram/Internal/Presentation.lean` | `GenDecl`, `Presentation`, `Presentation.compile`: checked declarations, the computed label table and the atomic double cones. Also `closure`/`fragment`. |
| `Diagram/Internal/Build.lean` | Formation: `Diag.comp`, `lift`, whiskering, `tensor2`, `embeddings`, `attach`, and boundary terms `ITerm.eval`. |
| `Diagram/Internal/Spec.lean` | `SpecDecl` → `Presentation` (boundary terms, dimension checks, duplicate names). |
| `Diagram/Internal/Walk.lean` | Lemmas on `walkCheck`/`slicesAux`; `FwdSound` at every level of `ops sig`. |
| `Diagram/Internal/Cell.lean` | `CheckedPres`, `Cell P k s t`, `Cell.identity`, `Cell.comp` (total, proved), `Cell.attach?`. |
| `Diagram/Internal/Lens.lean` | Block select/replace (`Diag.block`, `Diag.replaceBlock`) and its lens laws. |
| `Diagram/Internal/Dense.lean` | One-level agreement of the sparse checker and composite with the dense model. |
| `Diagram/Internal/Cod.lean` | `BwdComplete` and `CodOK` at every level of `ops sig`, and the unconditional `check_iff_zigzag`. |
| `Diagram/Internal/ConeMap.lean` | The dense map `coneZMap` of a sparse cone; `coneZMap_ok` (the cone checker against `ZMap.OK`); `IdOK`/`LeftUnit` at every level of `ops sig`. |
| `Diagram/Internal/CompCheck.lean` | `compOK_succOps`: the sparse composite `compS` of two checked rewrites exists and is checked, one level up from `CompOK` and `CompAssoc`. Segment form of a checked rewrite (`SegsOK`), cone witnesses as chains (`Chain`), the slices of a codomain (`slice_keep`, `slice_cone`). |
| `Diagram/Tactic/Internal.lean` | `diagram_signature`, `diagram_signature P from T`, `diagram% P (…)`, and the `diagram internal using P` tactic. It registers into T0's `templateExt`. |
| `Tests/Internal/*.lean` | `Walk`, `Monoid`, `EckmannHilton`, `Registry`, `Rejection`, `Proofs`. |

## 2. Canonical label class (ruling 1)

The label-composition table is computed from generator boundaries; nothing is written by
hand. Labels are computed in three steps:

1. Every point of the explosions of `∂⁻g` and `∂⁺g` is moved to its deepest iterated boundary
   (the first or last regular slice). On a length-0 zigzag the point is both, so both branches
   are kept and identified.
2. Strata are the classes joined by identity edges (union-find).
3. A stratum's label is its shallowest path (by depth, then source before target) plus the
   strictly `lexLt`-sorted coordinates on that path.

Rows `(l, gen v, λv, g) ↦ λu` come from step edges `u → v`. Conflicting rows give
`type/frame`. For the monoid, the computed cone of `m` equals K0's hand-written `mult`,
labels included (`Tests/Internal/Monoid.lean`).

**Typed ports.** Each port is recorded with the generator at its points: `GenEntry.ports :
List (FrameLabel × Gen)`. A class is joined by identity edges, so all of its points carry the
same generator. A conflict is rejected with `portConflict` (`type/frame`). K0's `checkLabel`
checks this generator against the incidence's source (`portGenerator`).

Structural equality of rewrites compares labels exactly (ruling 2). Comparing boundaries only
is a separate relation, which K1 does not define.

## 3. Proofs (ruling 5)

- `block_replaceBlock`, `replaceBlock_block`, `replaceBlock_replaceBlock`: lens laws on codes.
- `replaceBlock_ok`: replacement with a fixed interface preserves validity and the target.
- `walk_ok_iff`, `check_iff_dense`: a code checks iff its slices exist and every leg checks
  between them (`SliceOK`).
- `zigzag_ok_of_sliceOK`, `sliceOK_of_zigzag_ok`: `SliceOK` and `Zigzag.OK` over the
  operational level `opsLevel`. The direction to `Zigzag.OK` assumes `CodOK`: codomains of
  checked rewrites are valid.
- `mergeSegs_segMap`, `compS_dense`: the dense singular map of a sparse composite is the
  composite of the dense singular maps.
- `codOK_ops`: codomains of checked rewrites are valid at every level. The proof goes by
  induction with `BwdComplete` (backward application recovers the domain:
  `spliceBwd_spliceFwd`) and `walkCheck_spliceFwd` (a spliced cospan list still walks).
- `check_iff_zigzag`: unconditionally, a code checks iff its source checks and its slices form
  a valid dense zigzag (`Zigzag.OK`) over `opsLevel (ops sig n)`. Every way of producing a
  code (attach, compose, lens replace) ends in a checked code, so this covers all of them.

- `coneZMap_ok`, `ops_checkR_coneZMap_ok` (`Diagram/Internal/ConeMap.lean`): every cone of a
  checked rewrite has a valid dense map (`ZMap.OK`) from its source window to its target
  cospan. This covers the left/right/inner/empty conditions. The supporting facts are
  `IdOK` and `LeftUnit` (`[] ≫ r = r` for checked `r`) at every level of `ops sig`.
  Not done: the converse (that `ZMap.OK` implies `checkCone`), and the whole-rewrite dense
  map with identity bodies (`sparseToDense`).
- `compOK_succOps` (`Diagram/Internal/CompCheck.lean`): if `f : d → e` and `g : e → e'` are
  checked sparse rewrites out of a well-formed `d`, then `compS d f g` succeeds and is a
  checked rewrite `d → e'`. It holds one level up from a level with `CompOK` (composites of
  checked rewrites exist and check), `CompAssoc` (associativity on checked rewrites),
  `FwdSound`, `BwdComplete` and `CodOK`. The proof goes through `mergeSegs` on segments:
  `checkR_segsOK`/`checkR_of_segsOK` translate between a checked rewrite and its segment form
  `SegsOK`; `checkCone_iff` turns a cone check into a `Chain` of witnesses; `chain_post`
  postcomposes a cone's chain with a lower witness (`segSing`, using `CompAssoc`);
  `blockSing_chain` walks the `f`-block under one `g`-cone; `regsOf_chain` recomputes the
  regular witnesses; identity bodies become `keep` segments. `slice_keep`/`slice_cone`
  describe the slices of a codomain: regular slices at segment boundaries are the domain's,
  the singular slice at a cone is its target slice.
  Not done: `CompAssoc` one level up (so `CompOK` at every level), and `CompOK`/`CompAssoc`
  at level zero, which are properties of the label table (K2's `LabelLawful`).

## 4. Deferrals

- **Relations** are recorded as equations (`BdryPair`) and registered as T0 laws. They are
  not quotients and are not usable as cells.
- **Whiskering** in boundary terms only goes to depth 2 (`target.target` etc. for 2D).
- **Label conflicts and collapse classes** (presentations where the computed table is
  inconsistent, or labels that should be identified) are left to K3.
- **Module system**: all K1 files are listed in `scripts/module-system-pending.txt`, because
  they import pending K0/T0 files.

## 5. Interface changes made here

- `docs/Syntax.md`: `attach g at b #k` (manager-approved).
- `docs/Conventions.md` §9: `decode/duplicate-name`.
- `docs/Syntax.md`: invertible generators, `invertible cell α : f => g` and `invertible α` (decision 13, both
  forms). `GenDecl.invertible`/`GenEntry.invertible` default to `false`; `compileCell` takes the flag.
