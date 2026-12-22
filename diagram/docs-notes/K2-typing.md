# K2: reference typing

PLAN §7 K2. Builds on K0 (codes, `Theory.Shape`), N3 (`Theory.Normalize.Relative`) and K1
(`CheckedPres`, atomic cones).

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Typing/Point.lean` | Points of a code (`points`), the label at a point (`labelAt`), iterated boundaries, and `portGen`: the generator each frame label of an atomic cone carries. |
| `Diagram/Typing/Label.lean` | `labLevel sig`: the label level. Objects are `Cell0`; morphisms are `(a, label, b)`, and a step has to pass K0's `checkLabel`, which types each port by the generator recorded in `GenEntry.ports` (`sigPortGen`). `lawful_labLevel` proves it is an N3 `Lawful` level whenever `LabelLawful` holds (closed, cancellation steps neutral, associative). It is not rigid once a generator is invertible: cancellation steps `α^o → α^o' → α^o` compose to the identity. `labelLawful?` decides that, and `labelLawful?_sound` proves the decision correct. |
| `Diagram/Typing/Decode.lean` | `decD`/`decR`: sparse codes to dense `Zⁿ(labLevel)` (`sparseToDense` at each level). |
| `Diagram/Typing/Nbhd.lean` | Embedding trees `Emb`, `restrict`, `pullback`, and the minimal neighbourhood `nbhd` of a point, defined at every level. |
| `Diagram/Typing/NbhdOrder.lean` | The poset of points `𝒢ⁿ(X)` of a dense diagram (`le`), the realisation relation `rel f` of a map, good embeddings, and their laws (`PtBnd`): `rel` is closed under the orders, functorial (`rel (f ≫ g) = rel f ∘ rel g`), and `le` is transitive. |
| `Diagram/Typing/NbhdMin.lean` | `nbhd` is Dorn's minimal neighbourhood: `nbhd_spec`, `nbhd_minimal`, `nbhd_downClosed`. |
| `Diagram/Typing/PointDec.lean` | Code points are Dorn's points: `labD` (the label at a dense point), `mem_points_iff`, `labelAt_eq_labD`, `localTyped_iff_dense`, `nbhd_points`. |
| `Diagram/Typing/Degen.lean` | Degeneracy invariance: `nf_deg`, `nf_weakUnit`; the dense predicate `LocalTypedD` and `localTyped_iff_D`; `restrictZ_spec`, `pullback_id_iter`; local restrictions `resReg`/`resSing` (`nbRes_reg`, `nbRes_sing`); `TopDeg` (`TopDeg.degZ`) and `localTypedD_topDeg`, `localTyped_topDeg`. |
| `Diagram/Typing/Sound.lean` | Decode soundness: `ObjSound`/`MorSound`, `decZ_sound` (one level), level zero, `decD_sound_one`. |
| `Diagram/Typing/SoundMor.lean` | `MorSound` one level up (`morSound_succOps`), `DecId` one level up, the slices of a spliced diagram (`segsOK_slices`), position lemmas for segments and merged witnesses. |
| `Diagram/Typing/DecComp.lean` | `mergeSegs_flat` (the singular witnesses of a merged composite, by position), `segsOK_wit`, `decComp_succOps`. |
| `Diagram/Typing/DecInj.lean` | `DecInjO`, `DecInjM`, `IdOK`; `segs_unique`; `decInjO_succOps`, `decInjM_succOps`; level zero. |
| `Diagram/Typing/SoundAll.lean` | The bundle `Sound`, `compAssoc_of_dec`, `Sound.succ`, `sound0`, `compOK0`; `sound_ops`, `decD_sound`, `decR_sound`: every dimension. |
| `Diagram/Typing/Typed.lean` | Boolean equality `eqOps` and `eqOps_sound`; `nf` (N3 normal form, empty sink); `idTo`; `sides`, `PointTyped`, `LocalTyped`, `pointOK`, `checkLocal`; `pointOK_iff`, `checkLocal_iff`. |
| `Tests/Typing/Local.lean` | Kernel `decide` checks on K1's monoid. Typed: `x`, `f`, `m`, `e`, `(m f);m`, `f m`, `assoc`, plus `labelLawful?`. Rejected: `m`'s cone with the wrong generator, the wrong orientation, or a mislabelled port. |
| `Diagram/Typing/Pullback.lean` | Map-level pullback theory (Dorn's `thm:restriction_of_collapse`): `goodZ_uniq` (a good embedding is determined by its image), `restrictZ_ok`, `pullbackZ_ok`, `pullbackZ_comp`, the bundle `PbBnd` with `PbBnd.iter`; `nbhd_restrict_ok`, `nbhdValid`, `localTypedD_topDeg'`. |
| `Diagram/Typing/DegInv.lean` | Invariance at every depth: `PbDeg`/`pbDeg_iter` (pullback preserves degeneracies), `DegImg`/`degImg` (points of the two ends of a degeneracy correspond), `nbRes_deg`, `localTypedD_deg`, `localTypedD_nf`; for codes `localTyped_deg`, `localTyped_nf`, `localTyped_iff_nf`. |
| `Diagram/Typing/Formation.lean` | Formation rules: `nf_identity`, `localTypedD_identity` (identity); `zappend`, `localTypedD_append` (composition along the top boundary, both directions); for codes `decD_identity`, `decD_comp`, `localTyped_identity`, `localTyped_comp`; for checked cells `localTyped_cellIdentity`, `localTyped_cellComp`. |
| `Tests/Typing/Formation.lean` | Kernel checks of an identity and a composite on `m`; axiom audit of the formation rules. |
| `Diagram/Typing/SubEmb.lean`, `SubTyped.lean` | Sub-diagrams along good, downward closed embeddings: the bundle `SubBnd`, `nbhd_sub`, `labD_sub`, `pointTypedD_sub`; `localTypedD_cover` (a diagram covered by such embeddings is typed iff its restrictions are, Dorn `anc.tex:9392`). |
| `Diagram/Typing/Cover.lean` | Typing from the deepest points: a typed point has a typed neighbourhood (`nbRes_typed`, via `localTypedD_nf` and typed reference sides `refSide_typed`), so a checked code is typed once its deepest points (`deepPts`) are typed and their neighbourhoods cover all points; `checkCover`, **`localTyped_of_checkCover`** (a sufficient test, used for the syllepsis). |
| `Diagram/Typing/Lift.lean`, `Window.lean` | Operations `LOp` lifted slice by slice (`liftZ`, `liftZM`); parts `PartOK` and their lift `PartOK.zz`, covers `cover_zz`; towers of parts `Tower`/`TPart`. Full windows `full lo hi` of the first level. |
| `Diagram/Typing/WhiskerOp.lean`, `ConstDeg.lean`, `Whisker.lean` | Dense right whiskering: `zmapR`, `opR`, the parts `partR_X`/`partR_W` and `coverR`; the tower `opRUp`, side conditions `VRUp`; the constant lift `constUp` is the target of a degeneracy out of `Id^k W` (`degUp_deg`); `localTypedD_whiskerR`. |
| `Diagram/Typing/DecWhisker.lean`, `DecLift.lean`, `WhiskerDec.lean` | Decoding commutes with right whiskering: `decZM_append` (first level), the generic lift `LiftHyp`/`LiftHyp.succ`/`LiftHyp.walk`, `hypR`, `decD_whiskerRight0`, `decR_whiskerRight0`; the junction `pr_iff`, the side conditions `vr_of_pr`; for codes `localTyped_whiskerRight0`. |
| `Diagram/Typing/WhiskerOpL.lean`, `WhiskerL.lean` | Dense left whiskering: `zmapL`, `opL`, the parts `partL_X`/`partL_W` and `coverL`; the tower `opLUp`, side conditions `VLUp`; `localTypedD_whiskerL`. |
| `Diagram/Typing/DecWhiskerL.lean`, `WhiskerDecL.lean` | Decoding commutes with left whiskering: cones moved up by `shiftC` (`spliceFwd_prepend`, `sparseToDense_prepend`), `decZM_prepend` (first level), `shift1_eq` (`Rew.shift` at the first level), `hypL`, `decD_whiskerLeft0`, `decR_whiskerLeft0`; the junction `pl_iff`, the side conditions `vl_of_pl`; for codes `localTyped_whiskerLeft0`. |
| `Diagram/Typing/IdEmb.lean`, `WhiskerOpE.lean` | Identity embeddings `idE` at every level (`IdEmbOK`, `idOK_iter`); full windows `fullE` of a zigzag over any level, good, downward closed, restricting and pulling back as windows (`goodZ_fullE`, `down_fullE`, `restrict_fullE_eq`, `pb_fullE_eq`); the whiskering parts over any level (`partRE_X`, `partRE_W`, `partLE_X`, `partLE_W`, `coverRE`, `coverLE`). |
| `Diagram/Typing/WhiskerAt.lean` | Operations lifted from level `m + 1` (`upOp`, `upV`, `upE`, the tower `upTower`); constant lifts above `m + 1` are degenerate (`constK`, `degK_deg`); dense whiskering along the `m`-boundary, `localTypedD_whiskerL_at`, `localTypedD_whiskerR_at`. |
| `Diagram/Typing/WhiskerDecAt.lean` | Code whiskering along the `m`-boundary (`whiskerLA`, `whiskerRA`), decoding (`hypLA0`/`hypRA0` at level `m + 1`, `hypLA`/`hypRA` above, `decD_whiskerLA`, `decD_whiskerRA`), code junctions (`JLA`, `JRA`, `pla_iff`, `pra_iff`), and `localTyped_whiskerLA`, `localTyped_whiskerRA`. |
| `Tests/Typing/WhiskerAt.lean` | Axiom audit of whiskering along the `m`-boundary. |
| `Diagram/Typing/Tensor.lean` | Boundaries of codes (`decD_tgt`, `check_tgt`, `check_src`, `tgt_whiskerRight0_one`); the horizontal composite `localTyped_tensor2`. |
| `Diagram/Typing/Attach.lean` | Attaching at the target is composing with the one-cospan diagram over `tgt d` (`attachTarget_eq`, `localTyped_attachTarget`, every dimension); in dimension 2 that diagram is `g` whiskered on both sides (`attachCospan_whisker`, `localTyped_attachTarget2`). |
| `Diagram/Typing/CheckLift.lean`, `CheckWhisker.lean` | Checking in a context: cone checks move with the slices they read (`chain_transport`, `checkCone_transport`), so checked rewrites stay checked in a right context (`checkR_append`) or, moved up, a left one (`checkR_prepend`); checked diagrams glue and split (`checkD_append`, `checkD_split`); checked rewrites keep the walk end (`walkEnd_checkR`), so every slice of a checked diagram has the same boundary (`walk_glob`); the walk lift `walkCheck_map`. Whiskered 2-diagrams are checked: `check_whiskerRight0_one`, `check_whiskerLeft0_one`. |
| `Diagram/Typing/Embed.lean` | Embeddings of 1-diagrams are positions (`mem_embeddings1`), so the target splits as `A · p · B` (`split_of_embeddings1`); prefixes and suffixes of checked codes are checked (`check_prefix`, `check_suffix`). |
| `Diagram/Typing/Boundary.lean` | Boundaries of typed diagrams are typed: `ConesNondeg` (no atomic cone normalises to an identity), decided by `conesNondeg?` (`conesNondeg?_sound`), `refSide_succ_inv`, `localTypedD_reg`; for codes `decD_src`, `localTyped_src`, `localTyped_tgt`, `tgt_glob` (globularity of checked codes), `localTyped_comp_check`. |
| `Diagram/Typing/ConesTyped.lean` | Atomic cones are typed: `ConesTyped`, decided by `conesTyped?` (`conesTyped?_sound`); declared boundaries are typed: `BoundariesTyped`, decided by `boundariesTyped?` (`boundariesTyped?_sound`); points at regular heights are typed when their slice points are (`pointTypedD_reg_up`), so a dense diagram is typed when its regular slices and its points at singular heights are (`localTypedD_of_parts`, and `localTypedD_iff_parts` under `ConesNondeg`). |
| `Tests/Typing/ConesTyped.lean` | Kernel checks of `ConesTyped` on the shipped test signatures: the monoid with its associator, Eckmann–Hilton in dimensions 2 and 3 and with braidings, the walking 2-cell, beads, unit and counit, the adjunction with cusps, and the compiled internal monoid template. Axiom audit. |
| `Diagram/Typing/ConeSpec.lean` | What compilation records about atomic cones: `SigExt`, `compileDecl_inv`, `compileAux_spec`, `cones_spec` (each cone comes from its declaration, compiled against a signature the final one extends), `compileCell_inv`, `coneOf_succ`; slicing, points and labels do not read the signature (`slices_sig`, `points_sig`, `labelAt_sig`); `ipoints_of_points`; **`coneOf_shape`**: a positive-dimensional cone is `mk s [⟨coneOver s, coneOver t⟩]`, and its generator labels exactly one point, the positively oriented centre. |
| `Tests/Typing/ConeSpec.lean` | Axiom audit of the above. |
| `Diagram/Typing/CheckExt.lean` | Checks survive extending the signature: `OpsExt` (one level accepts more, with the same results), `OpsExt.succ` through `walkCheck_ext`, `checkCones_ext`, `compS_ext`; level zero `opsExt0` (`findGen_ext`, `checkLabel_ext`, `compose?_ext`); `opsExt`, **`check_ext`**, `tgt_sig`; atomic cones are checked over the final signature (`coneOf_check`). |
| `Tests/Typing/CheckExt.lean` | Axiom audit of the above. |
| `Diagram/Typing/ConeApex.lean` | The apex of an atomic cone: the code shape along the centre (`CodeApex`, `coneOver_apex`), its decoding (`ApexShape`, `apex_dense`), the neighbourhood of the centre is the identity embedding (`nbhd_center`), and **`apex_typed`**; `mem_points_of_labelAt`; **`conesNondeg_of_lawful`**: atomic cones are not degenerate for every presentation with lawful labels. |
| `Tests/Typing/ConeApex.lean` | `ConesNondeg` for the monoid from the general theorem; axiom audit. |
| `Diagram/Typing/Lawful.lean` | The typing theorems with `ConesNondeg P` discharged by `conesNondeg_of_lawful`: `localTypedD_reg_lawful`, `localTyped_src_lawful`, `localTyped_tgt_lawful`, `localTypedD_iff_parts_lawful`, `localTyped_attach2_lawful`, `localTyped_tensor2_of_check_lawful`, `localTyped_attach'_lawful`, `localTyped_attachSource_lawful`, **`localTyped_attachAt_lawful`**, `reg1_typed_lawful`, `word1_lawful`, `slice_word_lawful`, `cone_atomic_lawful`, `cone_count_lawful`. |
| `Tests/Typing/Lawful.lean` | Axiom audit of the above. |
| `Diagram/Typing/RegMinTyped.lean` | Typed 2-diagrams satisfy `RegMin`: the restricted neighbourhood of a point regular in both directions is the twice iterated identity on its label (`nbRes_reg2`); **`regMin_of_localTyped`**. |
| `Tests/Typing/RegMinTyped.lean` | `regMin_of_localTyped` on the atomic cone of a multiplication, with the hypotheses decided in the kernel. Axiom audit. |
| `Diagram/Typing/ConeBdry.lean` | Atomic cones are typed in general: decoded diagrams are globular (`Glob`, `glob_dec`); the end regular height as a part (`endH`, `endE`, `partEnd`); the iterated boundary `bdE` and the lifted side conditions (`vEnd`, `vEnd_glob`); points of the lifted part are typed (`pointTypedD_end`); the points of the apex shape (`apex_points`, `inImg_end`); `coneOf_bdry`, `coneOf_zero`; **`conesTyped_of_boundaries`**. Tested in `Tests/Typing/ConeBdry.lean`: `BoundariesTyped` on the shipped signatures, and `ConesTyped` from it on all but the monoid and the adjunction, whose `LabelLawful` is too costly to decide in the kernel. |
| `Diagram/Typing/PointKind.lean` | The two kinds of typed point, in every dimension: the label has the top dimension and the neighbourhood normalises to its decoded atomic cone, or the label has lower dimension and the neighbourhood normalises to an identity (`point_dichotomy`, `refSide_dim`). A unit-free neighbourhood that is not an identity is the decoded atomic cone (`cone_pointN`, the dimension-free `cone_point`). |
| `Tests/Typing/PointKind.lean` | Axiom audit of the above. |
| `Diagram/Typing/ConeNbhd3.lean` | Neighbourhoods of singular points in every dimension: at `sⱼ :: q` the restricted neighbourhood is the one-cospan diagram `legsN pA pB` of the pullbacks of the two legs (`nbRes_sing_legs`); the embedding of `[sₜ, sᵤ]` in a 2-diagram (`nbhd2_sing`); restrictions of 2-diagrams cut slices to windows and legs to pullbacks (`restrictZ_one`). |
| `Diagram/Typing/CodeWin.lean` | Windows of checked codes at every level: target windows of checked rewrites are checked rewrites out of the source window (`checkR_win`); windows of checked codes are checked (`checkD_win`) and decode to windows (`decZ_win`). |
| `Diagram/Typing/ConeWin1.lean` | The pullback of a decoded checked 1-rewrite along a target window is the decoding of the window rewrite (`decR1_win`). |
| `Diagram/Typing/CodeWin2.lean` | Checked 2-codes decoding to a restriction of a decoded checked 2-code are its windows (`code2_win`); segments that are `keep` outside a window give its cones moved up (`KeepOut`, `conesOf_keepOut`). |
| `Diagram/Typing/ConeWin2.lean` | `decR1_facts` in every dimension (`decRS_facts`); windows of 1-rewrites that are `keep` outside them (`KeepOutR`, `win1_shift`); coverage of a 2-level cone body by a column (`Cov3`); the parts of the pullback of a decoded 2-rewrite at a point of a covered cone (`pb2_parts`), which is not an identity (`cone_win_ne_id2`). |
| `Diagram/Typing/ConeCode3.lean` | Composites commute with whiskering a 1-diagram on both sides (`comp_whisk`); a checked 2-rewrite decoding to that pullback moves up to the cone (`cone3_code`). |
| `Diagram/Typing/ConeAtomic3.lean` | `UF3`; unit-free pullbacks (`uf_pb2`, `uf3_legs`); **`cone_atomic3`**, atomic cones of typed 3-diagrams in window form. |
| `Diagram/Typing/KeepDim3.lean` | Points of typed diagrams are labelled in their dimension (`lab_dim_le`); a decoded 2-rewrite is an identity at a kept height (`keep_singC`), so a kept column of a typed 3-diagram is passive (`keep_dim3`); target heights of cones (`coneExcess`, `tgtHt_conesOf`); **`partner3`**, the partner of a cone by target height. |
| `Diagram/Typing/SingSlice.lean` | Decoded legs are globular, so regular slices of singular slices are regular slices of regular slices (`cod_reg_of_glob`); in a typed diagram they are typed (`localTypedD_sing_reg`) and points `[sⱼ, rᵢ, …]` have labels of dimension at most `n` (`lab_sing_reg_dim`); `PassiveCov` (columns outside an atomic cone's column are passive) and **`cone_atomic3T`**, `cone_atomic3` with coverage from it. |
| `Diagram/Typing/CompKeep.lean`, `ColCov.lean`, `PassiveCovTyped.lean` | Composites segment by segment (`mergeSegs_at`, `comp_keep_keep`, **`comp_keep_seg`**); coverage of a cone by a column from wire and 2-cell bounds (`col_step`, `colCov`); **`passiveCov_of_typed`** and `cone_atomic3_typed`. |
| `Diagram/Typing/ColCovSet.lean`, `ColCovTyped.lean`, `ColAtomic.lean`, `Diagram/Internal/Eval/SpliceInv.lean` | MergeCover groundwork: coverage by a set of active columns (`KeepOff`, `KeepBlocks`, `col_stepS`, `colCovSet`); **`covSet_typed`**: every cone of a typed unit-free 3-code is covered by its active columns (`actCols`, the heights a target leg does not keep); the named hypothesis `ColAtomic` (per-column atomicity, the stripped neighbourhood of `[sⱼ, sₜ, sᵥ]` is an atomic cone or an identity); K1-eval's `splice` as the positional splice of window segment lists (`blocksSegs`, `conesOf_blocks`, `splice_eq_spliceC`). |
| `Diagram/Internal/Eval/Classify3.lean` | **`cone3_classify`**: `ConeClassified P d` (K1-eval) for checked, locally typed 3-diagrams, from `partner3`, `keep_dim3` and the named hypothesis `MergeCover` (every cone is the code of a disjoint merge cone whose 3-cells sit at 3-dimensional points of its target height). |
| `Diagram/Internal/Eval/ColItem.lean`, `PieceLocal.lean`, `ColItemTyped*.lean`, `ColItemEv.lean`, `ColItemAsm.lean`, `MergeSplice*.lean`, `MergeCoverTyped.lean`, `Diagram/Typing/CompWin.lean`, `ColDense.lean`, `ColAssemble.lean` | **MergeCover discharged**. `ColItem`: a column of a cone is an item of a merge cone (its windows are the item's local parts). `PieceLocal`: atomic cones have the declared boundaries; local slice lengths are `regLen`/`singLen` (`cell_local`, `ev_local`). `comp_win`: the window of a composite is the composite of the windows. **`colItem_of_typed`**: every active column of a typed cone is a `cell` or an `ev` item (`colAtomic_full`, `pb2_win`, `topDeg_square`). **`merge_of_items`**: a cone covered by its active columns, each an item, is a disjoint merge cone (splice equation via `splice_eq_spliceC` and `heightCode_heightAt`). **`mergeCover_of_typed`**, **`cone3_classify_typed`**. |
| `Tests/Typing/ConeAtomic3.lean` | Axiom audit of the dimension-3 window results above. |
| `Diagram/Typing/Orient.lean` | Negative and zero orientations, for a set of invertible generators `inv`: `oriAbove`, `cospanInv`, `invD` (the inverse diagram), `dirId`, `bubble`, `zeroOri`, `zeroCone`, `bubbleHalves`; `oriId` (the orientation change of a diagram, `dirId` at `zero`) and `tripleContract` (`g ; g⁻¹ ; g ⇛ g`, homotopy-rs's contraction of a mixed count); the reference codes `zeroRefs`/`mixRefs`/`refsOf`/`refsI` (`mixRefs`: that contraction and its inverse, for a positive point of an invertible generator and, from the inverse cone, a negative one), `sidesR`; `cone_mem_refsI`, `refsI_pos_mono`; `PointTypedI`, `LocalTypedI`, decided by `checkLocalI` (`checkLocalI_iff`); **`localTypedI_false`** (no invertible generators gives `LocalTyped`), `localTypedI_of_localTyped`. |
| `Tests/Typing/Orient.lean` | Kernel checks on the walking 2-cell made invertible: the inverse cone, `α ; α⁻¹` and the bubble are typed, and each is rejected when `α` is directed. Axiom audit. |
| `Diagram/Typing/OrientCone.lean` | The inverse of an atomic cone is typed. Relabelling codes by an injective map on labels that keeps generators (`rlD`, `rlR`) is a context operation (`ctxOK_rl`), and fixes checked codes whose generators it fixes (`Fixes`, `rl_check`); negating a cone over a diagram without `g` is relabelling by `flipG g` (`oriAbove_coneOver`); cone boundaries are checked over a signature without the generator (`coneOf_fresh`); the inverse cone is checked, from the target to the source, with apex `g` negatively oriented (`invD_spec`, `CodeApexC`, `apex_denseC`); **`invConeTyped`**. |
| `Diagram/Typing/OrientAgree.lean` | On checked codes typing agrees with the declared invertible generators: `labD_ptOK`, `labelAt_inv`, **`localTypedP_of_localTypedI`**, `localTypedI_of_localTypedP`, `localTypedP_iff_exists`. |
| `Tests/Typing/OrientUpstream.lean` | Kernel checks mirroring homotopy-rs on the walking invertible 2-cell: the shapes it accepts (`α⁰`, its inverse, the bubbles of `α` and `α⁻¹` and their inverses; the mixed contractions `α;α⁻¹;α ⇛ α`, `α⁻¹;α;α⁻¹ ⇛ α⁻¹` and their inverses) are checked and `LocalTypedP`-typed; the shapes it rejects (the zero cone, the halves of the bubble) are checked and untyped; zero points of a directed generator are rejected. Axiom audit. |
| `Tests/Typing/OrientCone.lean` | `invConeTyped` on the walking 2-cell and on a 3-cell of the Eckmann–Hilton scalars, with the hypotheses decided in the kernel. Axiom audit. |
| `Diagram/Typing/OrientBubble.lean` | The bubble is typed once checked. Dense typing with invertible generators (`PointTypedDI`, `localTypedI_iff_D`), regular points typed from their slice (`pointTypedDI_reg`), composites (`localTypedDI_append`, `localTypedI_comp`); `zeroG g` swaps `g`'s positive and zero orientations; the shape of the bubble, with apex `g⁰` (`bubble_spec`); **`bubbleTyped`**, with the named hypothesis `hck` that the bubble is checked. |
| `Diagram/Typing/OrientRestrict.lean` | Zero-transforming checked codes. `zeroG g` is a context operation over `ops sig` when `g` is invertible (`ctxZ`, from `ctxOK_rl` and `isCancel_inj`), so it commutes with checking and composing (`zero_checkD`, `zero_checkR`, `zero_comp`); slices of checked diagrams are checked (`slices_checked`). |
| `Diagram/Typing/CancelRows.lean` | The label row of a cancellation step: `x → g` labelled `l` followed by `g → g'` (another orientation of `g`) is labelled `l`, for an invertible `g` with an atomic cone (`coneOf_cancelRow`). `addRows` keeps the first row per key (`addRows_find`); earlier rows have earlier targets (`compileAux_inv`, `coneOf_compiled`). |
| `Diagram/Typing/OrientBubbleCheck.lean` | The bubble is checked (`bubble_check`), so typed with no further hypothesis (**`bubbleTyped'`**). Cones over slices by index (`coneSlices_get`); the directed identity along a cone over a `zeroG g`-fixed code is checked and composes to the zero-transform (`dirId_coneOver`); flipping commutes with directed identities (`dirId_flip`) and fixes zero-transforms (`oriAbove_flip`). |
| `Tests/Typing/OrientBubble.lean` | `bubbleTyped` on the walking invertible 2-cell, with every hypothesis, `hck` included, decided in the kernel; `bubbleTyped'` with none. Axiom audit. |
| `Diagram/Typing/AttachTyped.lean` | Dimension 2 from checks alone: `localTyped_three`, `localTyped_attach2` (attach along any embedding), `localTyped_tensor2_of_check`. |
| `Diagram/Typing/Rigid.lean` | Unit-free diagrams (`UnitFreeZ`, `UF`) are rigid for the normaliser (`rigid_zz`, `rigid_iter`), so a valid unit-free diagram is its own normal form (`nf_of_uf`). |
| `Diagram/Typing/ConesNormal.lean` | `ConesNormal P`: every atomic cone is checked and its decoding is its own normal form; the decision `conesNormal?` and `conesNormal?_sound`. |
| `Diagram/Typing/Words.lean` | Cospans of checked typed 1-diagrams are words: a weak unit or the unique cospan of the atomic 1-cone of a positive generator (`word1D`, `word1`); for the regular slices of a typed 2-diagram, `slice_word`. |
| `Diagram/Typing/ConeNbhd.lean`, `ConeCode.lean` | Windows `winZ`; restrictions and pullbacks along `.pt` windows (`restrictZ_base`, `pullbackZ_base`); the neighbourhood of a singular point of a 2-diagram (`nbRes2_sing`); codes decoding to windows (`code1_win`); the shape of decoded 1-rewrites (`decR1_facts`). |
| `Diagram/Typing/ConeAtomic.lean` | Cones by index (`conesOf_getElem?`, `nCones_take_eq`), cone checks against a window of slices (`checkCone_down`); the pullback at a cone is not an identity (`cone_win_ne_id`) and is decoded by the one-cone rewrite (`cone_win_code`); the cone at a unit-free point (`cone_point`); `cone_atomic`, `cone_count`. |
| `Tests/Typing/ConeAtomic.lean` | `conesNormal?` on the monoid presentation (kernel `decide`); axiom audit of the above. |
| `Diagram/Typing/ShiftComp.lean` | Shifts compose by adding offsets (`addOff`, `shift_shift`); `shift_cons` splits an embedding `e :: es` into the top-level shift after the shift into the slice. |
| `Diagram/Typing/AttachUp.lean` | The code operation `sh j e R N` (replace the `j`-dimensional source by `R`, shift the rewrites above by `e`), `SrcIs`; embeddings in every dimension (`mem_embeddings`, `split_of_embeddings`); `sh_cons` (an embedding `i :: es` is whiskering by `Pre` and `Post` after `sh` along `es`); `WhiskChecks`; `localTyped_sh`, `localTyped_attach`. |
| `Diagram/Typing/CheckCtx.lean` | Context operations `CtxOK` (φ on objects, ρ on rewrites, side condition `Q`: commute with applying, checking and composing) and their lift one level up (`CtxOK.succ`, via `chain_map`, `checkCone_map`, `mergeSegs_map`, `compS_map`); merges in a wider context (`mergeSegs_reindex`, `mergeSegs_keeps`, `mergeSegs_append_keeps`) and `compS_prepend`, `compS_append`; composing with `w` is a context operation (`ctxOK_left`, `ctxOK_right`). |
| `Diagram/Typing/WhiskChecks.lean` | Whiskering along the `m`-boundary is a context operation at every level (`ctxOK_LA`, `ctxOK_RA`), so it preserves checks (`whiskChecks`); `localTyped_attach'`. |
| `Diagram/Typing/AttachSource.lean` | Walks commute with context operations (`walkEnd_ctx`, `sh_fwd`, `sh_bwd`); attaching at the source is composing with the whiskered one-cospan diagram (`attachSource_eq`, `source_ctx`); `localTyped_attachSource`, and `localTyped_attachAt` for either boundary. |
| `Tests/Typing/Attach.lean` | Kernel checks of an attached diagram and of the embeddings of `f f` in `f f f`; axiom audit of the above. |
| `Tests/Typing/Whisker.lean` | Kernel checks of `m` whiskered by `f` on either side and of `m ⊗ m`; axiom audit of whiskering and `tensor2`. |
| `Tests/Typing/Degen.lean` | Identity levels on `f` and `m` are typed (kernel `decide`); axiom audit of the degeneracy theorems. |
| `Tests/Typing/DegInv.lean` | Axiom audit of the pullback theory and of invariance at every depth. |
| `Tests/Typing/Nbhd.lean` | On `m`: neighbourhoods of every dense point and of every code point, agreement of `labelAt` and `labD` on concrete points, and an axiom audit. |

## 2. The predicate

`PointTyped P m d p` holds when `p` is labelled by a positively oriented `c` with generator
`g` of dimension `k ≤ m`, and `NF(d//p) = NF(Id^{m-k} ⟦g⟧)`. Both sides are taken over
`labLevel P.sig`, so the comparison checks orientation, the source and target generators
of every incidence, frame labels (ports), and both boundaries, not only `g`. The restriction
uses `p` itself (note 06's `//ip_g` typo corrected). `LocalTyped` is `∀ p ∈ points`. It
quantifies over a finite set, so it does not depend on traversal order.

The predicate is applied **before normalisation**: the neighbourhood is cut from the code as
given, and only then normalised.

Ports are typed by one source of truth: K0's `GenEntry.ports` records the generator at each
port, and `checkLabel` checks it (#33). K2 reads the same table (`sigPortGen`). Before #33,
K2 carried its own typing `pg` read off the atomic cones. Without it the monoid's table was
not lawful (an `f → m` step with an `x` port). Now it is lawful under K0's own typing, and
the test proves this by `decide +kernel`. `portsAgree_eq` shows that any typing agreeing
with `checkLabel` gives the same ports.

## 3. Proved

- `lawful_labLevel`, `labelLawful?_sound`;
- `eqOps_sound`: Boolean equality decides equality of dense diagrams in every dimension;
- `pointOK_iff`, `checkLocal_iff`: `checkLocal = true ↔ LocalTyped`, with `LocalTyped` stated
  using propositional equality of normal forms;
- decode soundness (below).
- neighbourhood minimality (below);
- the map-level pullback theory, and invariance of local typing under every degeneracy
  (below).

**Decode soundness** holds in every dimension, for a lawful label table (`LabelLawful`,
decided by `labelLawful?`). `decD_sound`: a checked `n`-diagram decodes to a valid object
of `Zⁿ(labLevel sig)`. `decR_sound`: a checked `n`-rewrite decodes to a valid morphism
between the decoded endpoints. The proof is a joint induction (`sound_ops`) on the bundle
`Sound`:
- `ObjSound`, `MorSound`: decode soundness for diagrams and rewrites
  (`objSound_succOps` via `decZ_sound`; `morSound_succOps`).
- `DecId`, `DecComp`: identities and composites decode to identities and composites
  (`decId_succOps`; `decComp_succOps`).
- `DecInjO`, `DecInjM`: decoding is injective on checked codes (`decInjO_succOps`,
  `decInjM_succOps`).
- `IdOK`, `CompOK`, `CompAssoc`: the codes have checked identities, checked composites
  (K1's `compOK_succOps`) and associative composition (`compAssoc_of_dec`).
- `Lawful`: the label level is lawful (`Lawful.zz` one level up).

How the pieces fit:
- `decComp_succOps`. `compOK_succOps` makes the composite checked, so `morSound_succOps`
  decodes it. The singular maps compose (`compS_dense`), and so do the regular maps
  (`regDual_comp`). The regular components are identities, which compose by `Lawful`.
  The singular components come from `mergeSegs_flat`. Under a `keep` of `g`, the merged
  witness is `f`'s. Under a cone of `g`, it is `g`'s witness over a `keep` of `f`, and the
  lower composite of the two over a cone of `f`. That lower composite decodes through
  `DecComp` one level down. Identity-body stripping does not change the witnesses.
- `decInjM_succOps`. The two codomains decode to the same zigzag, so they are equal
  (`decInjO_succOps`). The singular maps and witnesses agree, the witnesses by `DecInjM`
  one level down. `segs_unique` then recovers the segments. A `keep` against a width-one
  cone with an identity witness is ruled out because `checkCone` rejects identity cones.
  Cone sources come from the domain and targets from the codomain. Regular witnesses are
  recomputed from the cone equations (`chain_reg_unique`).
- `compAssoc_of_dec`. Both bracketings decode to the same composite in the lawful level
  (`Lawful.assoc`), so they are equal by `DecInjM`. Level zero has checked composites
  under `LabelLawful.closed` (`compOK0`).

**Neighbourhood minimality** holds in every dimension, over any level `L`. The points of a
dense `n`-diagram `X` form Dorn's poset `𝒢ⁿ(X)` (`NbhdOrder`, `anc.tex:5780–5990`), stated
without reference to the neighbourhood code:
- `le X q p`: `q → p`. At the top level, the regular heights `rⱼ`, `rⱼ₊₁` lie below the singular
  height `sⱼ`. Then `(rⱼ, q) → (sⱼ, p)` when the leg `fwd j` relates `q` to `p`, and points at the
  same height compare in the slice.
- `rel f q p`: the realisation of a map `f` (Dorn's `R(f)`, at every depth). A regular height in
  the closure of a fibre has four two-step paths to the singular height. All of them are allowed,
  and no composite morphism is formed.
- `PtBnd`: `rel` is closed downwards and upwards, and `le` is transitive. The realisation is
  **functorial**, `rel (f ≫ g) = rel f ∘ rel g` (Dorn's `lem:order_realisation_functorial`, in
  every depth). The proof walks along empty fibres (`walk`, Dorn's edge induction).

`nbhd_spec`: for a valid `X` and a point `p` (`le X p p`), `nbhd X p` succeeds, the restriction
to it succeeds, and its image (`inImg`, read off the tree) is exactly `{q | le X q p}`.
`nbhd_minimal`: it is contained in every embedding whose image is downward closed and contains
`p`. `nbhd_downClosed`: its own image is such an embedding. These are Dorn's
`claim:minimal_endpoints_delimit_neighbourhoods` and `claim:minimal_subfamily_is_minimal`.

The proof is an induction on the level (`NbBnd.zz`) of three facts about good embeddings:
- restriction succeeds;
- pullback along a valid map succeeds, is good, and its image is the preimage `Pre (rel f)`;
- the neighbourhood is good, and its image is the down-set.

A good embedding is a window tree whose regular fibres are the leg-preimages of the adjacent
singular fibres. `pullbackZ` pulls a regular height back along one chosen path: `regC` of the
first regular height that hits it, or `fwd ≫ singC`. `contrib_rr`, `contrib_a` and `contrib_b`
show that every other path gives the same preimage. They use the conditions of `ZMap.OK` (`left`,
`right`, `inner`, `empty`), tightness, and functoriality one level down.

**Code points are Dorn's points** (`PointDec`). If a code `d` decodes to `D`, then
`p ∈ points d ↔ le D p p` (`mem_points_iff`), and the label of the code at `p` is the label of `D`
at `p` (`labelAt_eq_labD`, with `labD` read off the zigzag). No checking is needed, since decoding
succeeds only when every slice decodes. So `LocalTyped` quantifies exactly over the points of
`𝒢ᵐ(D)` (`localTyped_iff_dense`). For a checked code under `LabelLawful`, every code point has its
minimal neighbourhood in `D`, the restriction to it exists, and its image is the down-set of the
point (`nbhd_points`, from `decD_sound` and `nbhd_spec`).

**Degeneracy invariance, top level** (`Degen`). The permitted degeneracies are N3's,
`((labOps sig).iter n).Deg`. In the label level units are identities, so these insert
identity levels (weak units) at every depth. This is Dorn's notion. His collapses (`anc.tex:414`,
`defn:singular_collapse_map` `anc.tex:4119`, `defn:family_collapse_map` `anc.tex:4205`) are
label-preserving base changes along open surjections, injective on singular heights. Two cubes
are geometrically equivalent when they have a common collapse (`defn:sum_geom_equiv`,
`anc.tex:1256`). The comparison is by definitions, not a formal proof. Dorn states well-typedness
only for normalised cubes (`anc.tex:7655`). Here the predicate is stated on any representative,
and invariance is what makes that harmless.
- `nf_deg`: `nf (tgt δ) = nf (src δ)` for every degeneracy, from N3's `norm_comp_deg_eq`
  (correct operations, trivial units). `nf_weakUnit`: a weak unit has the identity's normal form.
- `LocalTypedD` is the predicate on a dense diagram. `localTyped_iff_D`: a code is typed iff its
  decoding is.
- `pullback_id_iter`: pulling back along an identity gives the identity on the restriction, in
  every dimension.
- `localTypedD_topDeg`: if `δ` inserts identity levels at the top level (`TopDeg`, which is a
  degeneracy by `TopDeg.degZ`), then `LocalTypedD δ.cod ↔ LocalTypedD δ.dom`. `localTyped_topDeg`
  is the same for codes. The proof compares points one by one. A hit height has the same local
  data on both sides (`nbRes_reg`, `nbRes_sing`). An inserted singular height has a weak unit as
  its neighbourhood, with the normal form of the regular neighbourhood next to it.
  - It assumes `NbhdValid`: restrictions of valid slices to their neighbourhoods are valid. This
    is needed for `nf_weakUnit`. `nbhdValid` (below) discharges it: `localTypedD_topDeg'`.

**Map-level pullback theory** (`Pullback`; Dorn's `thm:restriction_of_collapse`,
`anc.tex:1269`), over any lawful level, in every dimension. A joint induction (`PbBnd.zz`, in
the style of `NbBnd`) proves, for good embeddings:
- they have non-empty image and are **determined by their image** (`goodZ_uniq`). This is what
  lets the other facts ignore which path `pullbackZ` took: any two good embeddings of one slice
  with the same preimage are equal;
- the restriction of a valid diagram is valid (`restrictZ_ok`). The restricted legs are the
  pullbacks of the legs, along the singular fibre, to the adjacent regular fibres
  (`restrictZ_sem`);
- the pullback of a valid map `f` along a good `e` is a valid map
  `restrict (src f) e' → restrict (tgt f) e`, where `e'` is the pulled-back embedding
  (`pullbackZ_ok`). Its commuting squares are the pullbacks of `f`'s squares, by functoriality one
  level down (`PbBnd.sq`). `pullbackZ_inv` and `pullbackZ_sem` read off what a pullback records;
- pullback is **functorial**, `pullback (A ≫ B) e = (pullback A ∘ pullback B) e` with the composite
  restricted map (`pullbackZ_comp`).

`nbhd_restrict_ok`/`nbhdValid`: restrictions of a valid diagram to its neighbourhoods are valid.

**Degeneracy invariance, every depth** (`DegInv`).
- `pbDeg_iter`: the pullback of a degeneracy is a degeneracy. Strictness and the components come
  from the window; an unhit height of the restriction is unhit in `f`, and its composite is the
  pullback of `f`'s (functoriality).
- `degImg`: for a degeneracy `δ : X → Y`, every point `c` of `Y` has a point `a` of `X` with the
  same label and `rel δ · c = ↓a`, that is `Pre (rel δ) (↓c) = ↓a`; every point of `X` arises
  so. Three cases one level up (`relZ_reg_iff`, `relZ_hit_iff`, `relZ_unhit_iff`): a regular
  height goes along `regC`, a hit singular height along `singC`, an unhit one along the
  degeneracy `regC ≫ fwd`.
- `nbRes_deg`: at corresponding points the neighbourhood of `a` is the pullback of the
  neighbourhood of `c` (both are good with image `↓a`), so the restricted neighbourhoods are the
  two ends of a degeneracy and have the same normal form (`nf_deg`).
- `localTypedD_deg`: `LocalTypedD (tgt δ) ↔ LocalTypedD (src δ)` for every degeneracy.
  `localTypedD_nf`: a valid `D` is typed iff `nf D` is. For codes: `localTyped_deg`,
  `localTyped_nf`, and `localTyped_iff_nf` (a checked code and any code of its normal form are
  typed together).

**Formation rules: identity and composition** (`Formation`).
- `localTypedD_identity`: the identity on a typed `m`-diagram is typed. Its points are those of
  its one regular slice, and the restricted neighbourhood is the identity on the old one
  (`nbRes_reg`). Normal forms commute with identities (`nf_identity`, by computation), and the
  reference side `Id^{m+1-k}⟦g⟧` is the identity on `Id^{m-k}⟦g⟧` (`refSide_succ`, since
  `k ≤ m`).
- `localTypedD_append`: a composite `zappend X Y` along the top boundary is typed **iff** `X`
  and `Y` are. This is Dorn's argument for gluing (`anc.tex:9392`): the minimal neighbourhood of
  a point lies in one factor. Here the restricted neighbourhood at a regular height is read off
  the slice, and at a singular height off the cospan (`nbRes_reg`, `nbRes_sing`). The composite
  shares each slice and cospan with one of the factors.
- For codes: `decD_identity`, and `decD_comp` (the composite code decodes to `zappend` of the
  decodings, glued at `tgt d = src e`), so `localTyped_identity` and `localTyped_comp`. For
  K1's checked cells under `LabelLawful`: `localTyped_cellIdentity` and `localTyped_cellComp`.

**Formation rules: right whiskering** (`Whisker`, `WhiskerDec`).
- `localTypedD_whiskerR`: whiskering by a valid typed 1-diagram `W` at any depth
  (`opRUp W k`) preserves and reflects local typing, under the side conditions `VRUp`. The
  whiskered diagram is covered by two parts with downward closed images (`localTypedD_cover`):
  the factor, and `W` lifted constantly along the factor (`constUp`). The constant lift is the
  target of a degeneracy out of `Id^k W` (`degUp_deg`), so it is typed by `localTypedD_deg`.
- Decoding commutes with right whiskering (`decD_whiskerRight0`, `decR_whiskerRight0`) for
  checked codes whose 1-dimensional slices all end where `w` starts. At the first level this is
  `decD_comp` and `decZM_append`. Above it, `LiftHyp.succ` lifts any operation on codes that
  commutes with the walks and decodes to an operation on the label level. The junction
  condition of a checked code is read off its iterated source (`pr_iff`), and the dense side
  conditions follow from validity (`vr_of_pr`).
- `localTyped_whiskerRight0`: for checked `w`, `d` and checked whiskered code, with
  `(Diag.src1 n d).tgt = w.src`, the whiskered code is typed iff `d` is (given `w` typed).

**Formation rules: left whiskering and `tensor2`** (`WhiskerL`, `WhiskerDecL`, `Tensor`).
- `localTypedD_whiskerL`: the mirror of `localTypedD_whiskerR`, with parts `W` (heights
  `[0, |W|]`, constant) and the factor (heights `[|W|, |W| + |X|]`).
- Decoding commutes with left whiskering (`decD_whiskerLeft0`, `decR_whiskerLeft0`) for checked
  codes whose 1-dimensional slices all start where `w` ends. The rewrites are shifted by
  `Rew.shift (n + 1) (innerOffset |w| n)`; at the first level this moves every cone up by `|w|`
  (`shift1_eq`, `decZM_prepend`), and above it `LiftHyp.succ` applies with `ρ = Rew.shift`
  (the lifted shift is the next `Rew.shift` by `rfl`).
- `localTyped_whiskerLeft0`: for checked `w`, `d` and checked whiskered code, with
  `w.tgt = (Diag.src1 n d).src`, the whiskered code is typed iff `d` is (given `w` typed).
- `localTyped_tensor2`: for checked `d`, `e` with `tgt (src d) = src (src e)`, typed `src e`
  and `tgt d`, and checked whiskered codes, `tensor2 d e` is typed iff `d` and `e` are.
- `localTyped_attachTarget` (every dimension): `attachTarget d g emb` is typed iff `d` and the
  one-cospan diagram `Diag.mk (tgt d) [c shifted by emb]` are. `localTyped_attachTarget2`: in
  dimension 2, with `tgt d = A · src g · B` and `emb = [|A|]`, that diagram is
  `A ◁ (g ▷ B)`, so the attached diagram is typed iff `d` and `g` are (given `A`, `B` typed
  and the whiskered codes checked).
- `check_whiskerRight0_one`, `check_whiskerLeft0_one`: whiskering a checked 2-diagram by a
  checked 1-diagram where they meet gives a checked code.
- `split_of_embeddings1`: an embedding of `p` in a 1-diagram `t` is `[|A|]` with
  `t = A · p · B` and the junctions `tgt A = src p`, `tgt p = src B`.
- `localTyped_src`, `localTyped_tgt` (every dimension): the boundaries of a checked typed code
  are typed, under `ConesNondeg P`. The proof: a point of a regular slice is a point of the
  diagram whose restriction is the identity on the slice's (`nbRes_reg'`), and the reference
  side one dimension up is the identity on the reference side (`refSide_succ_inv`), unless the
  generator has exactly that dimension. Then the atomic cone would normalise to an identity,
  which `ConesNondeg` excludes.
- `localTyped_attach2`: attaching a checked one-cospan 2-diagram `g` at the target of a checked
  `d` along any `emb ∈ embeddings (src g) (tgt d)` gives a typed diagram iff `d` and `g` are.
  `localTyped_tensor2_of_check`: `tensor2 d e` of checked `d`, `e` meeting at the 0-boundary is
  typed iff both are. The only hypothesis beyond the checks is `ConesNondeg P`. It is decided
  by `conesNondeg?` (every cone's normal form has nonzero length; `conesNondeg?_sound`), and
  `decide` discharges it for the monoid and the Eckmann–Hilton scalars (Tests/Typing/Attach.lean).

**Whiskering along the `m`-boundary, every dimension** (`IdEmb`, `WhiskerOpE`, `WhiskerAt`,
`WhiskerDecAt`).
- Over the level `LL m`, the parts of whiskering are full windows `fullE` whose slices carry the
  identity embedding `idE` (the point at level zero, every height of every slice above). The
  identity embeddings satisfy the part laws at every level (`idOK_iter`, by `PartOK.zz`), and full
  windows restrict and pull back as windows (`restrict_fullE_eq`, `pb_fullE_eq`).
- `localTypedD_whiskerL_at`, `localTypedD_whiskerR_at`: whiskering by a valid typed
  `(m+1)`-diagram `W` along the `m`-boundary (`opL W`/`opR W` at level `m + 1`, lifted by
  `upOp`) preserves and reflects local typing at every level `n ≥ m + 1`. The `W` part is the
  constant lift `constK`, the target of a degeneracy out of the iterated identity (`degK_deg`).
- For codes, `whiskerLA m w N` composes with `w` at dimension `m + 1` and shifts rewrites by `|w|`
  at dimension `m + 1` above it; `whiskerRA m w N` composes on the other side. Decoding commutes
  with both (`decD_whiskerLA`, `decD_whiskerRA`); the dense junctions are the code junctions
  `JLA`, `JRA` (`pla_iff`, `pra_iff`), using injectivity of decoding at level `m`.
  `localTyped_whiskerLA`, `localTyped_whiskerRA`: for checked `w`, `d` and checked whiskered code,
  with the junction, the whiskered code is typed iff `d` is (given `w` typed). At `m = 0` these
  are the 0-boundary whiskerings again.

- `slice_word`: each cospan of a regular slice of a checked typed 2-diagram is `⟨id, id⟩` or
  `⟨step x g sp, step y g tp⟩` with `x`, `y`, `g` positive and `g`'s atomic cone the
  one-cospan 1-diagram `[c]`, given `ConesNondeg P` and `ConesNormal P` (decided by
  `conesNormal?`). The proof: at the singular point the neighbourhood is the cospan itself;
  if it is not a weak unit it is unit-free, hence its own normal form (`nf_of_uf`), and so is
  the atomic cone, so the two agree; decoding is injective on checked codes.
- `cone_atomic`: in a checked typed 2-diagram with no weak unit in any slice, every cone `k` of
  a forward leg raises a cell `g` (`k.body.target.fwd = step x g l`) whose atomic cone `a` is
  2-dimensional, the backward leg has a cone `kb` at the same index, `a.src.cospans` is
  `k`'s source and `a.cospans = [⟨[k], [kb]⟩]` (indices reset to 0). The proof: the
  neighbourhood of the point at `k`'s target is the one-cospan diagram of the pullbacks of the
  two legs (`nbRes2_sing`); it is unit-free (the slices have no weak unit and the pullback at
  a cone is not an identity), so it equals the decoded atomic cone. The one-cone rewrites
  `[⟨0, k.body⟩]` decode to the same pullbacks (`cone_win_code`), so injectivity gives `a`'s
  legs. Forward and backward legs have their cones at the same positions: a kept cospan
  beside a cone would put a 1-dimensional generator at a point whose reference is a 2-cone.
  So both legs have the same number of cones (`cone_count`).
  The weak-unit hypothesis is needed: a cone `[] → ⟨id, id⟩` beside another cone breaks the
  index matching.
- `partner3` (dimension 3, positional): the `cone_count` argument does not lift. A pure
  contraction opposite a keep is a checked, locally typed 3-diagram without weak units, half an
  interchanger (`Tests/Typing/HalfInterchanger.lean`), so cones need not pair by index. What
  holds is by target height `t` (index less the excess of earlier cones, `coneExcess`): the
  other leg has a cone at `t` with the same target (`cone_cone_target`), or it keeps `t`, and
  then every point `[sⱼ, sₜ, …]` is labelled in dimension at most 2 (`keep_dim3`): the kept
  height of the singular slice is a height of the regular slice (`keep_singC`), which is typed
  in dimension 2 (`lab_dim_le`). So a cone carrying a 3-cell has a partner. This is the form of
  K1-eval's `ConeClassified` (`tgtHt`).
- `cone_atomic3` (dimension 3, window form): in a checked, locally typed 3-diagram without
  weak units in its slices or their 1-dimensional slices (`UF3`), let both legs of cospan `j`
  have cones `b`, `b'` at the same target height `t`, covered by a column `u` of the singular
  1-slice (`Cov3 u`: the target legs and singular witnesses are `keep` outside `[u, u+1]`, and
  each source cospan's legs are `keep` outside the source window of the witness at its height).
  Then the point `[sⱼ, sₜ, sᵤ]` is labelled by a positive generator whose atomic 3-cone has one
  cospan `⟨fa, ba⟩`, and `Rew.shift 2 [p, u] fa = [⟨p, b⟩]`, `Rew.shift 2 [p', u] ba = [⟨p', b'⟩]`
  at the cones' positions. This is K1-eval's `MItem.cell u g` piece. The proof: the
  neighbourhood is `legsN pA pB` (`nbRes_sing_legs`, `nbhd2_sing`). Each leg, source cospan and
  singular component of the pullbacks is the decoding of a checked window rewrite out of a
  window code (`decR1_win`, `win1_shift`), which moves up by `u` by coverage (`pb2_parts`). The
  forward pullback is not an identity, since otherwise `b` would be an identity body
  (`cone_win_ne_id2`). A cospan with identity legs in either end would give a weak unit in `d`,
  so the neighbourhood is unit-free (`uf_pb2`, `uf3_legs`) and is the decoded atomic cone
  (`cone_pointN`). Injectivity of decoding identifies the cone's source, target and singular
  witnesses. Its regular witnesses are composites, and composites commute with whiskering
  (`comp_whisk`, from `compS_prepend`/`compS_append`), which gives `cone3_code`.
- Singular slices (`SingSlice`): decoded legs have identity regular components, so each regular
  slice of a singular slice is a regular slice of a regular slice, and is typed in a typed
  diagram (`localTypedD_sing_reg`, `lab_sing_reg_dim`). Coverage for an atomic cone (target legs
  `keep` outside the column `u`) is `PassiveCov`, and `cone_atomic3T` is `cone_atomic3` under it.
- Passive columns (`CompKeep`, `ColCov`, `PassiveCovTyped`): `passiveCov_of_typed` proves
  `PassiveCov` under hL, hC and UF3, so `cone_atomic3_typed` needs only the target legs. No normal
  forms are needed. Outside `u` the target cells are wires (`lab_sing_reg_dim'` via the kept
  target leg). The cones of the source legs make 2-cells (`cone_tgt2`, from dimension-2
  `cone_atomic`). The singular components of a witness are incidences, which raise dimension
  (`checkR0_dim`), so over a wire the source legs keep. Then, along the source heights
  (`col_step`), `regᵢ = srcᵢ.fwd ≫ singᵢ` keeps outside `u`, and `comp_keep_seg` shows that
  `singᵢ` keeps there too: otherwise the merged body would be `singᵢ`'s cone over the same
  cospans, an identity body. `Cov3`'s window clause now reads the window off segment lists of
  the witness that reach `u`, since segment lists over shorter sources can end before `u`.
**Attaching in every dimension** (`AttachUp`).
- The one-cospan diagram that `attachTarget d g emb` composes with is `sh n emb T (n + 1) g`
  (`attachCospan_sh`): `g` with its source replaced by `T = tgt d` and its cospan shifted by
  `emb`.
- An embedding `i :: es` of `p` into `t` (`mem_embeddings`) splits `t` as `Pre · p' · Post`,
  where `p'` is `p` with its source embedded along `es` in the slice `R` of `t` at `i`
  (`split_of_embeddings`). Then `sh` along `i :: es` into `t` is `sh` along `es` into `R`,
  whiskered by `Post` and then by `Pre` along the `(j-1)`-boundary (`sh_cons`). The shifts
  compose because offsets add (`shift_shift`, with `innerOffset k n = 0ⁿ ++ [k]`).
- `localTyped_sh`: by induction on `j`, with `localTyped_whiskerLA`/`localTyped_whiskerRA` at
  each step, `sh j emb t (N + 1) d` is checked and, for typed `t`, typed iff `d` is. `Pre`,
  `Post` and `R` are checked and typed because `t` is (`three_parts`, `localTyped_tgt`).
- `localTyped_attach`: in every dimension, attaching a checked one-cospan `g` at the target of a
  checked `d` along any `emb ∈ embeddings (src g) (tgt d)` gives a typed diagram iff `d` and `g`
  are, given `ConesNondeg P` and `WhiskChecks P`, the statement that whiskering along the
  `m`-boundary preserves checks.
- `localTyped_attachSource`: attaching a checked one-cospan `g` at the source of a checked `d`
  along any `emb ∈ embeddings (tgt g) (src d)` gives a typed diagram iff `d` and `g` are. The
  embedding splits `src d` as `Pre · G' · Post`, with `G'` the target of `g` embedded along
  `es` in the slice `R`. The diagram `X = sh n' es R g` is checked, and its target is `G'`,
  because `sh` commutes with applying rewrites (`sh_fwd`, `sh_bwd`, `walkEnd_ctx`). By
  globularity the source of `X` ends where `Post` starts, so `X` whiskered by `Post` and `Pre`
  is checked, its target is `src d`, and its source is the one `attachSource` computes, since
  checked legs can be applied in both directions. So the attached diagram is that whiskered
  diagram composed with `d` (`attachSource_eq`, `source_ctx`). `localTyped_attachAt` covers
  both boundaries, for every embedding that `attachEmbeddings` offers.
- `whiskChecks`: `WhiskChecks P` holds for every presentation, so `localTyped_attach'` needs only
  the checks and `ConesNondeg P`. A context operation (`CtxOK`) is a map `φ` on objects and `ρ`
  on rewrites of one level that commutes with applying, checking and composing rewrites, for
  checked objects satisfying a side condition `Q`, with `ρ` injective and fixing the identity.
  It lifts one level up to `phiZ φ ρ` and `liftR ρ` (`CtxOK.succ`): cone checks are chains of
  slices, legs and lower composites (`chain_map`, `checkCone_map`), and composites are merges of
  segments built from the same data (`mergeSegs_map`, `compS_map`). At dimension `m + 1`,
  whiskering is composing with `w` (`ctxOK_left`, `ctxOK_right`): a merge only reads the
  slices and cospans it reaches, so it is unchanged in a wider context with the positions moved
  up (`mergeSegs_reindex`), and kept segments pass through (`compS_prepend`, `compS_append`).

**Atomic cones are typed** (`ConeBdry`, Dorn's construction "Adjoining a generating
`k`-morphism"). `conesTyped_of_boundaries`: for a presentation with lawful labels whose declared
boundaries are typed (`BoundariesTyped`), every atomic cone is typed (`ConesTyped`).
- The cone of a point is the point itself (`coneOf_zero`). A positive-dimensional cone comes from
  a declaration whose boundary is its source and target (`coneOf_bdry`).
- The apex is typed (`apex_typed`). Every other point of the apex shape is a run of `k` singular
  heights `S0` followed by a regular height `i ∈ {0, 1}` (`apex_points`).
- Decoded maps have identity regular components at every depth (`glob_dec`). So every slice at
  depth `k` of a valid decoded diagram has the same end slice `bdE k`: the first regular slice at
  each depth above, then the first or last one (`vEnd_glob`).
- The end regular height, with the identity embedding of its slice, is a part of the identity
  operation that restricts to the identity zigzag on that slice (`partEnd`). Lifted through the
  levels, it is the constant part of Dorn's argument. Its image is downward closed, it contains
  the point (`inImg_end`), and it restricts to the end slice lifted constantly, which is the
  target of a degeneracy out of the iterated identity (`degK_deg`). So the point is typed when
  `bdE k` is (`pointTypedD_end`). `bdE k` is an iterated regular slice of the cone's source or
  target, so it is typed (`bdE_typed`).

**Orientations** (`Orient`). `LocalTypedI P inv` extends the predicate by a set `inv` of
invertible generators. A positive point is compared with the iterated identity on its atomic
cone, as before. A negative point of an invertible generator is compared with the iterated
identity on the inverse of the cone (`invD`: start at the target, invert and reverse the cospans,
with `neg` on the labels above each rewrite's dimension). A zero point of an invertible generator
is compared with the iterated identity on one of the references `zeroRefs`, which are exactly
homotopy-rs's accepted zero-point shapes, measured on homotopy-core's `typecheck` and mirrored by
kernel tests (`Tests/Typing/OrientUpstream.lean`). In `g`'s own dimension the references are
`g⁰ : s → g⁰ ← t` (`zeroOri`, both legs zero-transformed) and its inverse. One dimension up they are
the bubble of `g` and of `g⁻¹` (`bubble`), and their inverses (the cancellations
`g ; g⁻¹ ⇛ id`, `g⁻¹ ; g ⇛ id`). homotopy-rs rejects the zero cone `s → g⁰ ← s` (`zeroCone`) and the
halves of the bubble (`bubbleHalves`), so they are not references, and the tests check that they are
untyped. The invertibility of the generator is the cancellation evidence. A faithful port of
homotopy-rs's check (`collapse_simplicies`: orientation- and direction-blind label-chain sets after
a greedy union-find collapse) was ruled out, because its specification is the greedy algorithm
itself (about 1000 lines, no general theorems). A point of a directed generator
must be positive. The constructions follow homotopy-rs (Provenance K2-O1 to K2-O3).
- `checkLocalI_iff`: the checker decides the predicate.
- `localTypedI_false`: with no invertible generators the predicate is `LocalTyped`, so every
  theorem about `LocalTyped` is the case `inv = fun _ => false`.
- `localTypedI_of_localTyped`: typed diagrams stay typed when generators are made invertible.
- `localTypedP_of_localTypedI` (`OrientAgree`): on checked codes, typing for any `inv` gives
  typing for the declared invertible generators (`LocalTypedP`), since every non-positive point
  of a checked code is labelled by a declared invertible generator (`labelAt_inv`).

**The inverse of an atomic cone is typed** (`OrientCone`). `invConeTyped`: for a presentation
with lawful labels whose declared boundaries are typed, the inverse cone of an invertible
generator is `LocalTypedI`.
- Relabelling codes by an injective map on labels that keeps generators commutes with applying,
  checking and composing rewrites (`ctxOK_rl`); applying alone needs only injectivity
  (`ctxF_rl`), and a checked code is fixed when its generators
  are (`rl_check`). The boundaries of a cone are checked over the signature before the
  generator (`coneOf_fresh`), so they are fixed by `flipG g`, which reverses the orientation of
  `g`. Negating a cone over them is relabelling by `flipG g` (`oriAbove_coneOver`, which holds
  for any injective relabelling sending `⟨g, pos⟩` to `⟨g, pos * o⟩`).
- So the inverse cone is the target with the relabelled legs swapped. It is checked, it goes
  from the target to the source, and its apex is `g` negatively oriented (`invD_spec`).
- The apex is typed: its neighbourhood is the whole diagram, and its reference code is the
  inverse cone. Every other point is positively oriented and typed as in `ConeBdry`
  (`pointTypedD_end`).

**The bubble is typed once checked** (`OrientBubble`). `bubbleTyped`: for a presentation with
lawful labels whose declared boundaries are typed, the bubble of the atomic cone of an
invertible generator is `LocalTypedI`, given the named hypothesis `hck` that it passes
`Diag.check` (which `decide` discharges for a concrete presentation; discharging it in general
is §4.4).
- Zero-transforming a cone leg is relabelling by `zeroG g`, which swaps the positive and zero
  orientations of `g` (`oriAbove_coneOver`), and applying rewrites commutes with it
  (`ctxF_rl`). So the bubble has source `id s`, target `g ; g⁻¹`, and apex `g⁰`
  (`bubble_spec`, `CodeApexC`); no check is needed for this.
- The apex is typed against the bubble itself (the first of `zeroRefs`). A point at depth zero
  lies in `id s`, or in `g ; g⁻¹`, which is typed as a composite of the cone and its inverse
  (`localTypedI_comp`, `invConeTyped`); its neighbourhood is the identity on the one in its slice
  (`pointTypedDI_reg`). Every deeper point is positive and typed by `pointTypedD_end`.
- `zeroG` is a context operation for checking (`ctxZ`): cancellation steps join any two
  orientations of a generator (homotopy-rs `colimit_base`), so they read only generators and
  whether the orientations differ, which every injective generator-preserving relabelling keeps
  (`isCancel_inj`). Until they were generalised (they went only into `g⁰`), `zeroG` broke them,
  and `OrientRestrict` restricted the operations (`opsS`) and reflected codes into them.

**Zero-transforming codes** (`OrientRestrict`, `CancelRows`), the framework for discharging
`hck`.
- Over `ops sig`, zero-transforming commutes with checking and composing (`zero_checkR`,
  `zero_comp`).
- The level-zero composite of a cone leg `x → g` (label `l`) with the cancellation step
  `g → g⁰` is labelled `l` (`coneOf_cancelRow`). Compilation adds that row (`cancelRows`),
  `addRows` keeps it as the first with its key (`addRows_find`), and no earlier row has target
  `g` (`compileAux_inv`).

**The bubble is checked** (`OrientBubbleCheck`), discharging `hck` (`bubble_check`, and
`bubbleTyped'` without it).
- Expand half: by induction along the cone (`dirId_coneOver`), the directed identity on each
  cone over a code `y` fixed by `zeroG g` is checked, is not an identity, checks into the
  zero-transform, and composes with the cone to the zero-transform of the cone. The base case
  is the cancellation row (`coneOf_cancelRow`); the step uses `zero_checkR`/`zero_comp`.
- Contract half: the same with `flipG g` applied (`ctxOK_rl`, `dirId_flip`), using that
  flipping fixes zero-transforms (`oriAbove_flip`, `oriAbove_oriAbove`: `neg · zero = zero`).

**Typed 2-diagrams satisfy `RegMin`** (`RegMinTyped`). `regMin_of_localTyped`: over a
presentation with lawful labels, every regular point of every regular slice of a typed 2-diagram
is labelled by a 0-cell. The restricted neighbourhood of such a point is the twice iterated
identity on its label, which normalises to an identity (`nbRes_reg2`, `nf_identity`). For a
generator of dimension `k`, the reference side is the `(2 - k)`-fold identity on its atomic cone.
For `k = 1` and `k = 2`, the cone does not normalise to an identity (`conesNondeg_of_lawful`).
For `k > 2` there is no reference side. So `k = 0`.

All use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no
`native_decide`.

## 4. Not yet done (K2 obligations still open)

1. ~~Invariance under permitted degeneracies~~: done (`localTypedD_deg`, `localTyped_nf`; §3).
2. **Formation rules preserve `LocalTyped`.** Identity and composition along the top
   boundary are done (`localTyped_cellIdentity`, `localTyped_cellComp`; §3). The derivations
   are interpreted soundly by decode soundness (§3). Still open:
   - Right and left whiskering and `tensor2` are done (`localTyped_whiskerRight0`,
     `localTyped_whiskerLeft0`, `localTyped_tensor2`; §3). **Attach at the target** is done in
     every dimension from the checks alone (`localTyped_attach'`; §3). **Attach at the source**
     is done too (`localTyped_attachSource`, `localTyped_attachAt`; §3). Their `ConesNondeg P`
     hypothesis holds whenever labels are lawful (`conesNondeg_of_lawful`), so
     `localTyped_attachAt_lawful` needs only the checks and `LabelLawful P.sig`.
3. ~~**Atomic cones are typed**~~: done for every presentation with lawful labels and typed
   declared boundaries (`conesTyped_of_boundaries`; §3). Compilation checks that the declared
   boundaries are well formed but not that they are typed, so the statement assumes
   `BoundariesTyped`, as Dorn's does. The kernel decides it for a concrete presentation
   (`boundariesTyped?_sound`), and `ConesTyped` directly (`conesTyped?_sound`). The converse
   direction for dimension 2 is done: cones of typed 2-diagrams without weak units are atomic
   (`cone_atomic`, `slice_word`; §3). In dimension 3 the atomic case is done in window form
   (`cone_atomic3`; §3), and the partner is positional (`partner3`; §3): a contraction
   opposite a keep is typed. Regular slices of singular slices are typed
   (`localTypedD_sing_reg`), and coverage follows from typing (`passiveCov_of_typed`), also for
   the set of active columns of any cone (`covSet_typed`). Every cone is classified as a merge
   (`cone3_classify_typed`, §1): K1-eval's `ConeClassified` under `LabelLawful`, `ConesNormal`,
   `ConesUF` (decidable, `conesUF?`), the declared boundaries of 3-generators (`hB3`), the checks,
   `LocalTyped` and `UF3`. `MergeCover` is discharged by `mergeCover_of_typed`.
   `ConesUF` does not follow from `ConesNormal`: `Tests/Typing/ConesUFCounter.lean` has a
   presentation whose atomic cones are all normal while a 3-cone's source slice contains a
   weak unit (its labels are not lawful). Whether `LabelLawful` plus `ConesNormal` implies
   `ConesUF` is open; a proof would need lawful labels to force `RegMinD`/`LegsGlob` on declared
   boundaries, normality of a cone to pass to its boundaries, and `slices_uf_of_normal` one
   level up.
4. **Orientation**: K2's side is done for a given set of invertible generators (`LocalTypedI`,
   §3), inverse cones are typed in general (`invConeTyped`), and on checked codes typing agrees
   with the declared invertible generators (`localTypedP_of_localTypedI`). Invertibility is
   declared and K0 admits inverses and bubbles (#280, #286). The zero-point references
   are homotopy-rs's accepted shapes, test-driven; the faithful port of its check was ruled out
   (§3). The bubble of every invertible generator with an atomic cone is checked (`bubble_check`), so
   typed with no hypothesis (`bubbleTyped'`; `OrientRestrict`, `CancelRows`,
   `OrientBubbleCheck`; §3).
5. **Completeness**: generating every locally typed diagram is a separate theorem (PLAN),
   and it is out of scope.
