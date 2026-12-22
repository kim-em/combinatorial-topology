# K1-eval: evaluation of internal diagrams in stated models

PLAN §7.1 K1 (second semantics), §2.2 (five relations). Builds on K1 (`CheckedPres`, `Cell`,
atomic cones). Covers dimensions `n ≤ 2`; in dimension 2, heights of one or several disjoint
events, and the binary interchanger.

**Release label.** The internal mode is still the *free-presentation release*: evaluation is
established for stated models of dimension `n ≤ 2` and for checked 2-cells that resolve into
heights (`resolveH`). Every checked, locally typed 2-cell with no weak unit in its slices
resolves (`Cell.resolveH?_isSome_of_typed`, §8). N4 equivalence implies equal evaluation on cells
with no weak unit in any slice, with or without identity levels (§8a, §8b), and on resolved cells
with weak units in their slices, over presentations passing `bdUnitFreeB` (§8d). Soundness of N4 for general cells and evaluation in
`n = 3` are not established; Gray categories, 3-events that are generators, the reading of 3-diagrams whose heights are such 3-events, the values of contractions of two events as interchangers, and the evaluation of 3-cells that resolve into such steps are defined (§8h–§8l), with the local Gray coherence relations for interchangers of events (§8m). A checked, locally typed 3-cell with no weak unit in its slices (`UF3`) has exactly one resolution, so a well-defined value in every Gray model, over presentations passing decidable checks (§8zd). In dimension 4, the target (Gray-enriched sesquicategories), 4-events on lists of 3-generator events, their values and `Model4` are defined (§8zf–§8zi); 4-diagrams whose 3-slices are lists of 3-generator events or of cospan steps are read as 4-events (§8zj, §8zu). Diagrams with weak units under their cones do not resolve
exactly (§8).

## 1. Files

| File | Contents |
|---|---|
| `Diagram/Internal/Eval/Model.lean` | Declared boundaries (`bd1`, `bd2`, `bd3`, `atom2`). Letters and words (`letter?`, `wEnd`). `Gens1` and the unbiased composite `evalW`, `evalW_append`. `Model0` (sets), `Model1` (categories). Events (`evOK`, `evApply`, `seqOK`, `seqApply`, `evCode`, `seqCode`). `Gens2`, `evalEv`, `evalEv_eq`, `evalSeq`. `Model2` (strict 2-categories). |
| `Diagram/Internal/Eval/Eval.lean` | `evalCell1`, `evalCell1_comp`. `readEv`, `Tagged`/`taggedB`, `seqCode_inj`. `decodeEv`, `resolve`, `resolve_sound`, `resolve_complete`. `Resolution`, `Cell.resolve?`, `Resolution.ext_tagged`, `evalCell`, `evalCell_unique`. `Gens2.evalSeq_append`. |
| `Diagram/Internal/Eval/Interchange.lean` | `strictInterchange` (and `'`, `''` with arbitrary reassociations). Words in five blocks (`take₅_fst` …), `evOK_of_split`, `evApply_split`. `Gens2.evalEv_split`, `evalSeq_pair`, `evalW_eq₃`. `interchange_ok₁`, `interchange_ok₂`, `interchange_tgt`, `Gens2.evalSeq_interchange`. |
| `Diagram/Internal/Eval/Order.lean` | `split_of_evOK`, `evOK_data`, `evApply_eq`, `cut_right`, `swap_split`, `swap_ok`, `swap_tgt`, `Gens2.evalSeq_swap`. |
| `Diagram/Internal/Eval/Schedule.lean` | `Steps` (`refl`, `trans`, `cons`, `swap`). `srcLen`, `tgtLen`, `blkLen`, `off`, `sched`, `off_le`, `off_congr`, `off_update_ge`, `off_update_lt`. `steps_insert`, `steps_sort`. `evOf`, `gapOf`, `baseOf`, `Sep`, `off_none`, `sched_desc`, `sched_rtl`, `steps_sched`. |
| `Diagram/Internal/Eval/HeightSep.lean` | `sep_of_sortedE`, `sep_of_walkCheck`, `ResolutionH.sep`, `ResolutionH.steps_sched`. |
| `Diagram/Internal/Eval/Gray.lean` | `GrayCategory` (mixin on a `Category`), notation `⊲ ⊳ ⊲₃ ⊳₃`, `whiskerLeft_of_eq_id`, `whiskerRight_of_eq_id`, `interchange_congr_left/right`, `interchange_id_left`, `interchange_id_right`. `thinHom`, `thinIso`, `thinBicategory`, `thinBicategory_strict`, `StrictGray` and its instance, `StrictGray.interchange_hom`. |
| `Diagram/Internal/Eval/GrayEval.lean` | `gray_whiskerLeft_eqToHom`, `gray_eqToHom_whiskerRight`, `grayWhiskerWhisker`. `Gens2G`, `evalEv`, `evalEv_eq`, `evalSeq`, `evalSeq_append`, `evalEv_split`, `evalSeq_congrW`, `evalSeq_whisker`. `Gens2.toGray`, `Gens2.evalSeq_toGray`. |
| `Diagram/Internal/Eval/Model3.lean` | `bd4`, `atom3`, `Bd3` (heights `hs`, `hs'` and their event lists `es`, `es'`), `bd3Ev?`, `bd3Ev?_spec`, `HSorted`. `Ev3`, `ev3At`, `ev3OK`, `ev3ApplyAt`, `ev3Apply`, `ev3Code`, `seq3OK`, `seq3Apply`, `seq3Code`, with the typing lemmas (`ev3At.split`, `ev3At.word`, `ev3At.apply_ok`, `ev3At.apply_tgt`, …). `Gens2G.evalSeqTo`, `ctx`, `ctx₃`, `evalSeqTo_ctx`, `evalEv3At`. `Gens3`, `Gens3.evalEv3`, `Gens3.evalSeq3`. |
| `Diagram/Internal/Eval/Model3H.lean` | `Model3` (with `rel3` on heights and `eq4` on steps), `Model2.toModel3`. |
| `Diagram/Internal/Eval/Sides.lean` | `SidesRes`, `SidesResolve`, `sidesResolveB`, `Model2.eq3_of_sides`, `Model2.eq3_nonvacuous`, `Model3.rel3_of_sides`. `SidesRes4`, `SidesResolve4`, `sidesResolve4B`, `Model3.eq4_of_sides`, `Model3.eq4_nonvacuous`. `Bd3Read`, `bd3ReadB`. |
| `Diagram/Internal/Eval/Resolve3.lean` | `readEv3`, `readEv3_shift`, `Tagged3`, `tagged3B`, `tagged3_of_tagged3B`, `readEv3_ev3Code`, `ev3Code_inj`, `seq3Code_inj`. `decodeEv3`, `resolve3`, `resolve3_sound`, `resolve3_complete`. `Resolution3`, `Cell.resolve3?`, `Resolution3.ext_tagged`, `evalCell3`, `evalCell3_unique`. |
| `Diagram/Internal/Eval/Ichg.lean` | `whiskerRight₃Iso`, `grayPair₁`, `grayPair₂`. `Five` (a word cut into `U s₁ M s₂ V` around two events), `five_of_swap`, `Five.ok₁`, `Five.ok₂`, `Five.tgt₁`, `Five.tgt₂`, `Five.e₀`, `Five.e₁`, `Five.α`. `Gens1.evalW_eq₃`. `Gens2G.evalSeq_pair`, `Gens2G.pair₁`, `Gens2G.pair₂`, `Gens2G.ichg`, `Gens2G.evalSeqTo_split₃`, `Gens2G.ichgIn`. |
| `Diagram/Internal/Eval/Ctr.lean` | `flat_append`. `Ctr`, `Ctr.y'`, `Ctr.src`, `Ctr.tgt`, `Ctr.apply`, `Ctr.OK`. Codes: `Ctr.fwdAt`, `Ctr.bwdAt`, `Ctr.sing`, `Ctr.mid`, `Ctr.body`, `Ctr.code`. `swap_in`, `Ctr.OK.split`, `Ctr.OK.flat_eq`, `Ctr.OK.apply_ok`, `Ctr.OK.apply_tgt`, `Ctr.OK.five`. `Gens2G.ctrIsoLf`, `Gens2G.ctrIso`. |
| `Diagram/Internal/Eval/Resolve3H.lean` | `MStep.Read`, `Step3OK`, `Steps3OK`, `steps3Apply`, `steps3Code`, with the typing lemmas. `Gens3.evalSteps`. `decodeStep`, `decodeStep_sound`, `mapM_bind`, `MStep.code_eq`, `decodeStep_code`. `resolve3H`, `resolve3H_sound`, `resolve3H_complete`, `steps3Code_inj`. `Resolution3H`, `Cell.resolve3H?`, `Resolution3H.ext_tagged`, `evalCell3H`, `evalCell3H_unique`. |
| `Diagram/Internal/Eval/MergeSeg.lean` | `MergeG.keep`, `pairGo`, `pairBwd`, `pairCones`, `MStep`, `segsNext`, `SegsOK`, `MStep.segs`, `MStep.next`, `MStep.OK`, `MStep.code`, with the typing lemmas. `pairCones_single`, `pairCones_fwd`, `pairCones_bwd`, `MStep.code_single`. `Gens3.segsVal`, `Gens3.mstepVal`. |
| `Diagram/Internal/Eval/ReadMerge.lean` | `mapM_length`, `mapM_cons_some`, `mem_of_mapM`. `Tagged3Bwd`/`tagged3BwdB`. `itemCands`, `prodCands`, `mcands`, `readMergeG`, `readMergeG_sound`. `mem_prodCands`, `atom3_none_of_atom2`, `shL`, `readCone_shiftList`, `piece_target`, `readHeight_splice`, `mem_itemCands`, `readMergeG_isSome`. |
| `Diagram/Internal/Eval/Height.lean` | `heightAux`, `heightCode`, `heightsCode`, `heightCode_single`, `flat`. `readCone`, `readHeight`, `readHeight_heightCode`, `heightsCode_inj`. `decodeHeight`, `resolveH`, `resolveH_sound`, `resolveH_complete`. `ResolutionH`, `Cell.resolveH?`, `ResolutionH.ext_tagged`, `evalCellH`, `evalCellH_unique`. |
| `Diagram/Internal/Eval/GComp.lean` | `shiftEvs`. `take_whisker`, `drop_whisker`, `evOK.le`, `evOK_whisker`, `evApply_whisker`, `seqOK_whisker`, `seqApply_whisker`. `strictWhiskerWhisker`. `Gens2.evalSeq_congrW`, `Gens2.evalSeq_whisker`. `FTree`, `FTree.events`, `FTree.code`, `FTree.OK`, `FTree.OK.seqOK`, `FTree.OK.resolve`. `Gens2.evalSeq_gen`. |
| `Diagram/Internal/Eval/Resolve.lean` | Presentation checks `BdTyped`/`bdTypedB`, `AtomBdry`/`atomBdryB` and `Atom1Letter`/`atom1LetterB` (`atom1`). `Split` (a height on disjoint blocks of its slice), `Split.cons'`, `Split.seqOK`. `HChain`, `HChain.src_end`, `decodeHeight_of`, `resolveH_of_chain`, `Cell.resolveH?_isSome`. |
| `Diagram/Internal/Eval/Place.lean` | `Placed` (the cones of the two legs of a cospan on common gaps), `split_first`, `placed_of_splice`. |
| `Diagram/Internal/Eval/Chain.lean` | `shiftEvs_shiftEvs`, `shift_atomCone`, `AtomPair`, `AtomPair.bdry`, `height_of_placed`. |
| `Diagram/Internal/Eval/ResolveTyped.lean` | `AtomCone`/`atomConeB`. `atom2_of_coneOf`, `atom1_of_coneOf`, `letter?_inv`, `wEnd_slice`. `slices_source`, `checkR_cones`. `Resolvable`, `RaisesTwo`, `slice_letters`, `height_of_typed`, `hchain_of_typed`. `unitFree`, `unitFree_sound`, `Cell.resolveH?_isSome_of_typed`. |
| `Diagram/Internal/Eval/IdLevel.lean` | `insDeg`, `insDeg_topDeg`, `slicesAux_idLevel`, `drop_idLevel`, `heightsCode_dropLevel`, `evalCellH_heq_of_flat`, `Cell.dropLevel`, `Cell.dropLevels`, `evalCellH_eq_of_equivalent_unitFree`. |
| `Diagram/Internal/Eval/Unit1.lean` | `dropC`, `AvoidC`, `posF`, `posB`. `spliceFwd_drop`, `spliceBwd_drop`, `spliceFwd_side`, `checkCones_drop`, `slicesAux_mark`, `checkR_drop`, `fwd_drop`, `bwd_drop`, `checkD_drop`. |
| `Diagram/Internal/Eval/Unit2.lean` | `u0`, `AvoidD`, `Marked`, `erase2`, `pos2`. `walk_erase2`, `slices_erase2`, `walkEnd_erase2`, `check_erase2`, `erase2_get`. Presentation check `BdUnitFree`/`bdUnitFreeB`, `bdUnitFree_of_bdUnitFreeB`. |
| `Diagram/Internal/Eval/UnitDec.lean` | `marked_topDeg`, `comp_ins_square`, `dec_square`, `insD`, `strandDeg`, `strandDeg_deg`, `nf_erase2`. |
| `Diagram/Internal/Eval/Unit3.lean` | `wEnd_unit`, `Gens1.evalW_unit`, `heq_whisk`, `heq_comp`, `Gens2.evalEv_heq_split`. `Del`, `erE`, `erP`, `erEv`, `erPos`, `evOK_unit`, `seqOK_unit`, `Gens2.evalSeq_unit`. |
| `Diagram/Internal/Eval/Unit4.lean` | `lenS`, `lenT`, `SortedE`, `SideE`, `SL`, `TL`, `erEv_height`. `AgreeB`, `heightAux_drop`, `SideB`, `agree_of_posF`. `SortedC`, `spliceFwd_sorted`, `sortedE_of`, `sideE_of`, `sideB_of`, `heightAux_avoid`. `erH`, `heights_erase2`. |
| `Diagram/Internal/Eval/Unit5.lean` | `withWord`, `heightsCode_avoid`, `Cell.dropUnit`. `spliceFwd_nomem`, `spliceBwd_nomem`, `slices_nomem`, `unitFree_of_resolved`. `evalCellH_heq_of_nf_unitFree`, `evalCellH_heq_of_nf`, `evalCellH_eq_of_equivalent_units`. |
| `Diagram/Internal/Eval/Normal.lean` | `levelFree`, `uf2_dec`, `nfZ_eq_nf`, `decD_of_decV`, `eq_of_equivalent`, `Cell.ext_code`, `evalCellH_eq_of_equivalent`. |
| `Diagram/Internal/Eval/GraySesqui.lean` | `GraySesqui` (Gray-enriched sesquicategories: hom Gray categories, strict Gray functors of whiskering by 1-cells), notations `⊴ ⊵ ⊴₃ ⊵₃ ⊴₄ ⊵₄`, `StrictGray4`. |
| `Diagram/Internal/Eval/SesquiEval.lean` | `Gens2S`, `evalEv`, `evalSeq`, `evalSeq_append`, `evalSeq_whisker`, `evalSeqTo`, `ctx`, `ctx₃`, `evalSeqTo_ctx`, `evalEv3At`; `Gens3S`, `evalEv3`, `evalSeq3`. `Gens2G.toSesqui`, `Gens2G.evalSeq_toSesqui`, `Gens2G.evalSeqTo_toSesqui`, `Gens3.toSesqui`. |
| `Diagram/Internal/Eval/Ev3Whisker.lean` | `cx`, `cx_id`, `cx_comp'`, `cx_eqToHom`, `cx_comp`. `Ev3.shift`, `shiftEvs_take`, `shiftEvs_drop`, `ev3At_whisker`, `ev3ApplyAt_whisker`, `seq3_whisker`. `Gens2S.ctx₃_id`, `Gens2S.ctx₃_comp`, `Gens2S.ctx₃_ctx₃`, `Gens3S.evalEv3_eq`, `Gens3S.evalEv3_whisker`, `Gens3S.evalSeq3_whisker`. |
| `Diagram/Internal/Eval/Model4.lean` | `atom4`, `Bd4`, `Bd4.blk`, `bd4Ev?`, `bd4Ev?_spec`, `Ev4`, `ev4At`, `ev4OK`, `ev4ApplyAt`, `ev4Apply`, `ev4Code`, `seq4OK`, `seq4Apply`, `seq4Code`, `seq3OK_append`, `seq3Apply_append`, `ev4At.blk`, `ev4At.apply_ok`, `ev4At.apply_tgt`. `Gens3S.evalSeq3_append`, `cx₄`, `Gens3S.blk4`, `Gens3S.blk4₄`, `Gens3S.ev4_src`, `Gens3S.ev4_tgt`, `Gens3S.evalEv4At`. `bd5`, `Gens4`, `Gens4.evalEv4`, `Gens4.evalSeq4`, `Model4`. |
| `Diagram/Internal/Eval/GSortS.lean` | `Gens2S.evalSeqTo_append'`. `Gens2S.GSteps` (`refl`, `trans`, `ofEq`, `vac`, `pre`, `cons`, `app`, `swap`), `Gens2S.swapK`, `Gens2S.insSteps`, `Gens2S.sortSteps`. `Gens2S.ctrIsoLf`, `Gens2S.ctrIso`. |
| `Diagram/Internal/Eval/MergeValS.lean` | `Gens2S.ctx_split`, `Gens2S.inCtx`. `Gens3S.sortIso`, `Gens3S.mid_tgt`, `Gens3S.mergeMid`, `Gens3S.mergeVal`, `Gens3S.segsVal`, `Gens3S.mstepVal`, `Gens3S.evalSteps`, `Gens3S.evalCell3H`, `Gens3S.evalCell3H_unique`. |
| `Diagram/Internal/Eval/GrayCohS.lean` | `grayWL₃Iso`, `grayWR₃Iso`, `conjIso`, `grayFarIso`, `gray_stretch`. `ev3At.stretch`, `stretch_apply`, `pairE₂'`, `pair_ok₂`, `pair_ok₁`, `pair_end`, `pair_apply₁₂`. `Gens2S.farIchg`, `Gens2S.evalEv3At_inCtx`, `Gens2S.ichgEv3`. |
| `Diagram/Internal/Eval.lean` | Aggregate. |
| `Tests/Internal/Eval.lean` | The monoid in a monad (`monModel`), Eckmann–Hilton (`eh`), resolution by `decide`, the negative test. |
| `Tests/Internal/EvalInterchange.lean` | The interchanger on `f f f f` with `m : f f ⇒ f`. |
| `Tests/Internal/EvalHeight.lean` | The contracted beads (RV Example 1): one height, read back by `resolveH`, with the value of the uncontracted diagram. |
| `Tests/Internal/EvalGComp.lean` | The trees `(m ▷ f) ; m` and `f ◁ m`, their events and codes; the whiskering law on `f ◁ m ▷ f`. |
| `Tests/Internal/EvalResolve.lean` | Checked, locally typed 2-diagrams that `resolve` or `resolveH` reject: an identity level, and a weak unit under a cone. The presentation checks, a `Split` height, and `(f m) ; m` resolved through an `HChain` built by hand and by the resolution theorem (`fmm_resolves`). |
| `Tests/Internal/EvalNormal.lean` | The interchanger on `f f f f`: both sides unit-free and level-free, and not `Equivalent` (`interchange_not_equivalent`). A code with an identity level is `Equivalent` to the code without it, and cells with these codes have equal values (`leftI_eval`). |
| `Tests/Internal/EvalGray.lean` | `StrictGray` of a strict 2-category, its identity interchanger, the unit laws in any Gray category, and a Gray structure missing an axiom (negative test). |
| `Tests/Internal/EvalModel3.lean` | The 3-generators of `Mon` as event lists; `assoc` as a 3-event in context and two 3-events in sequence (kernel `decide`); `Mon` in `StrictGray` via `Model2.toModel3`; the negative test `Fields missing: eq4`. |
| `Tests/Internal/EvalResolve3.lean` | `Mon` is tagged in dimension 3; the associator cell resolves to one 3-event; its cone shifted by one letter resolves on `f f f f`; unshifted and identity cospans are rejected (kernel `decide`); the cell's value in the Gray model and its independence of the resolution. |
| `Tests/Internal/EvalCtr.lean` | Contraction codes: the hand-written `EH` contractions, and K4's `contractBase` on beads and on a generator with a two-letter source. A typed contraction of `a ; b` and its merged height; the wrong order is rejected. The contraction values of the `EH` scalars in any Gray category. |
| `Tests/Internal/EvalResolve3H.lean` | `EH`'s interchange contraction and half braid resolve into cospan steps; `resolve3` rejects the half braid; their values in any Gray category, independent of the resolution. A 3-generator next to a contraction on `a a` (checked by kernel `decide`) resolves into a generator step and a cospan step. The associator cell resolves into one generator step. |
| `Tests/Internal/EvalTreeCheck.lean` | The magma passes `genIdsUniqueB` and `srcPosB`; the code of the typed tree `(m ▷ f) ; m` checks on `f f f`, with target `f` (`FTree.OK.check`). |
| `Tests/Internal/EvalSides.lean` | `R : α ⊗ α = id` with the two beads at one height: no event list codes its source (`no_events`), its sides resolve (`sidesResolveB`), and every `Model2` makes the height the identity (`R_holds`). |
| `Tests/Internal/EvalLocal3.lean` | `θ : α ⊗ α ⇛ id`, a 3-generator whose source is one height of two beads: its boundary reads into heights, it has a value in every `Gens3` and in `Model2.toModel3`, and it passes `bd3ReadB`, so the resolution theorem covers it. The 3-cell `θ` resolves into one merge cospan (a piece with a local height of two events); `θ` beside a passive bead on one source height and on two, disjoint, sorted and read back from their codes. |
| `Tests/Internal/EvalGraySesqui.lean` | `StrictGray4` of a Gray category: its whiskering is the Gray whiskering and its 4-cells are equalities; a `GraySesqui` missing an axiom (negative test). |
| `Tests/Internal/EvalSesqui.lean` | `Mon`'s Gray model read in `StrictGray4`: the same values of event lists, and the associator as a 3-event in context. |
| `Tests/Internal/EvalModel4.lean` | `inv : assoc ; assoc' ⇛ id`: its boundary as heights and 3-events, the 4-event in context at an event offset and at a letter offset, a wrong offset rejected (kernel `decide`); the values of a 4-event and of a list of 4-events in every `Gens4`; a `Model4` without its obligations (negative test). |
| `Tests/Internal/EvalMergeS.lean` | In every `GraySesquiI`: the contraction of `a ; b` in both orders, the sort and the merge cospan of θ beside a bead, the half braid resolved into steps (independent of the resolution). The interchange contraction and the half braid in `StrictGray4` of a Gray category and in `Shift4`. |
| `Tests/Internal/EvalGrayCohS.lean` | θ on both beads of `beads`: the two 3-events in the other order, both orders ending at both beads `β`, and the interchanger of their values in every Gray-enriched sesquicategory and in `Shift4`. |
| `Tests/Internal/EvalAxioms.lean` | Axiom audit. |

## 2. Stated models

A model of `P` in dimension `n` interprets generators of dimension `≤ n` and proves every
declaration of dimension `n + 1` (cell or relation) and every relation of dimension `≤ n` as an
equation between the values of its sides. Nothing is generated. A model that omits a proof does
not typecheck (`Tests/Internal/Eval.lean`, `Fields missing: eq3`).

- `Model0 P α`: points in a set; 1-dimensional declarations are equalities of points.
- `Model1 P C`: a Mathlib category. A 1-diagram is a word of letters, one per cospan. A letter is
  a weak unit or `x → g ← y` through the source and target ports of a positive 1-generator
  `g : x → y` (as declared). `evalW` is the unbiased composite: one value for each composable
  word. `evalW_append` is the unbiased associativity law.
- `Model2 P B`: a strict 2-category (`Bicategory` + `Bicategory.Strict`). A monoidal category is
  the one-object case (`MonoidalSingleObj`). The test proves that `C ⥤ C` is strict as a
  one-object 2-category. A 3-dimensional declaration `s ⇒ t` is the equation `eq3` between the
  values of every pair of resolutions of `s` and `t` into heights (several events per height,
  each height applied right to left, `flat`; the codes of heights are `heightsCode`). One event
  per height is the case `es.map ([·])` (`heightsCode_singletons`, `flat_singletons`).

Generators are assigned on their **declared** boundaries (`bd1`, `bd2`), so the interpretation
of a 2-generator is a 2-cell between the values of its declared boundary words.

## 3. Events, resolution and evaluation

An event `(k, i)` applies the 2-generator `i` at letter offset `k` of a word. It is typed
(`evOK`) when the block at `k` is the declared source of `i`, the prefix ends at its start
point, and both declared boundaries are typed words between the same points. Its code is the
atomic cospan of `i` shifted by `k` (`evCode`). This is what `attach … at target` and
whiskering produce. An event list is a bottom-up formation sequence: vertical composites of
whiskered generators.

`evalEv` is `eqToHom ≫ (U ◁ ⟦i⟧) ▷ V ≫ eqToHom`, where `U` and `V` are the values of the prefix
and the suffix. `evalSeq` is the vertical composite. `evalEv_eq` states the value from its data,
and the proofs use it.

`resolve` reads each cospan of a 2-diagram as an event (`readEv`: the index of its single
forward cone and the generator at its singular point). It keeps the event only if the event is
typed on the current word and its code is exactly the cospan. So:

- `resolve_sound`: a resolution is a typed event list whose code is the input.
- `resolve_complete`: on a tagged presentation (each atomic 2-cone reads as its own generator at
  offset 0, `Tagged`, decided by `taggedB`), every typed event list is found from its code.
- `seqCode_inj`: on a tagged presentation the code determines the events. Hence
  `Resolution.ext_tagged`: a checked cell has at most one resolution, and `evalCell` depends
  only on the code (`evalCell_unique`).
- Composition laws: `evalCell1_comp` (dimension 1, `Cell.comp`), `evalSeq_append` (dimension
  2, concatenation of event lists).

Typing is decided on codes. A checked code that fails it has no value (`resolve? = none`); no
value is invented.

## 4. The interchanger

`strictInterchange`: in a strict 2-category, for `η : S₁ ⟶ T₁` and `θ : S₂ ⟶ T₂`,
`(U ◁ η) ▷ (M ≫ S₂ ≫ V)` then `((U ≫ T₁ ≫ M) ◁ θ) ▷ V` equals `((U ≫ S₁ ≫ M) ◁ θ) ▷ V` then
`(U ◁ η) ▷ (M ≫ T₂ ≫ V)`, with reassociations (`eqToHom`) between them. It is
`whisker_exchange` after normalising the whiskerings. The primed forms take any proofs of the
reassociations, which is the form the event values produce.

On events (`Gens2.evalSeq_interchange`): on the word `U s₁ M s₂ V`, where `s₁` and `s₂` are the
declared sources of `i₁` and `i₂`, the list `[(|U|, i₁), (|U| + |t₁| + |M|, i₂)]` has the value of
`[(|U| + |s₁| + |M|, i₂), (|U|, i₁)]`, up to the `eqToHom` that identifies the two final words
(`interchange_tgt`). `interchange_ok₁` and `interchange_ok₂` show that both lists are typed. The
proof rewrites each event with `evalEv_split`, which states the value of an event with its prefix
and suffix values replaced by equal 1-cells (by `subst`), and then applies `strictInterchange''`.

For any word (`Eval/Order.lean`, `Gens2.evalSeq_swap`): if `(k₁, i₁)` then `(k₂, i₂)` is typed on
`w` and `k₁ + |t₁| ≤ k₂`, it has the value of `(k₃, i₂)` then `(k₁, i₁)`, where
`k₃ + |t₁| = k₂ + |s₁|`. The swapped list is typed (`swap_ok`), and both end at the same word
(`swap_tgt`). The typed events cut `w` into `U s₁ M s₂ V` (`swap_split`).

## 5. Several events per height

A cospan with several forward cones is a height of disjoint events. A height is the list of its
events, left to right, each at its offset in the source word. `heightCode` merges the atomic
cospans: forward cones are shifted to the source offsets and backward cones to the target offsets
(the source offset plus the change of length to the left). This is the form contraction
produces. The contracted beads of RV Example 1 have the cospan `heightsCode [[(0, α), (1, β)]]`
(`Tests/Internal/EvalHeight.lean`). A one-event height has the code of its event
(`heightCode_single`).

A height is evaluated right to left (`flat`), since an event does not move the offsets of the
events to its left. Any other order has the same value (`Eval/Schedule.lean`, `steps_sched`).
A state records which events are done; in a state, an event sits past the blocks to its left
(their targets if done, their sources if not) and the gaps between them (`off`). A schedule is a
list of event indices, each performed at its offset in the current state (`sched`). If the
source blocks are disjoint and left to right (`Sep`), every typed schedule of all the events is
related by `Steps` to the reversed height: the reversed height is typed, ends at the same word,
and has the same value up to `eqToHom`. On a presentation with `AtomBdry`, every height of a checked code
is separated (`Eval/HeightSep.lean`, `sep_of_walkCheck`). The forward cones of a checked cospan
are sorted with disjoint sources (`spliceFwd_sorted`), and each source is the declared source of
its generator (`sortedE_of`). So order independence holds for every height of a resolution with
no further hypothesis (`ResolutionH.steps_sched`). The right-to-left schedule is the reversed height
(`sched_rtl`). The proof sorts the schedule into descending order by insertion (`steps_sort`);
each step swaps an event past a later one to its right (`Steps.swap`, from `evalSeq_swap`). `resolveH` reads each cospan as a height (`readHeight`, one event per
forward cone), keeps it only if its merged code is the cospan and its events are typed, and is
sound and complete (tagged case) as `resolve` is. `evalCellH` evaluates a `ResolutionH` and
depends only on the code (`evalCellH_unique`).

In the beads test, the uncontracted diagram (`α` then `β`) and the contracted one (`β` then `α`
at one height) have equal values in every strict 2-category (`contract_value`).

## 6. Formation trees and the whiskering coherence law

A formation tree (`FTree`) is a generator, an identity on a word, a vertical composite, or a
whiskering `u ◁ T ▷ v` by words on both sides. One-sided whiskerings take `[]`. Its bottom-up
formation sequence (`FTree.events`) is `[(0, i)]` for a generator. A composite concatenates the
events of its parts. A whiskering shifts the events by `|u|`. The code of a tree is the code of
its events (`FTree.code`). A typed tree (`FTree.OK`, from `a` to `b`, from word `w₁` to `w₂`)
has typed events from `w₁` to `w₂` (`FTree.OK.seqOK`). On a tagged presentation its code
resolves to its events (`FTree.OK.resolve`).

The value of a tree is the value of its events. It is computed by structural recursion:
- a generator is its interpretation (`Gens2.evalSeq_gen`);
- a vertical composite is the composite (`Gens2.evalSeq_append`);
- a whiskering is the whiskered value. This is the **whiskering coherence law**,
  `Gens2.evalSeq_whisker`: the shifted events on `u w v` have the value
  `(⟦u⟧ ◁ ⟦es⟧) ▷ ⟦v⟧`, up to reassociation.

The law is proved by induction on the events. Each event is rewritten by `evalEv_split`, and
`strictWhiskerWhisker` collapses a whiskered whiskering in a strict 2-category.

`evOK` requires the offset to lie within the word (`e.1 ≤ |w|`). Without that, an event whose
source is empty could sit past the end, and whiskering would move it into `v`.

## 7. Tests

- **Monoid in a monad.** `Mon` is evaluated in `MonoidalSingleObj (C ⥤ C)` at `T` with
  `MonObj T`: `f ↦ T`, `m ↦ μ`, `e ↦ η`. The 3-cells `assoc`, `lunit` and `runit` are proved
  from `MonObj.mul_assoc`, `one_mul` and `mul_one` (`assoc_val`, `lunit_val`, `runit_val`). The
  proof method: rewrite each event with `evalEv_eq`, then close by a lemma in clean form
  (`assoc_key`) whose identities match the `eqToHom`s definitionally.
- **Eckmann–Hilton.** `a ; b` and `b ; a` are different codes (`Tests/Internal/EckmannHilton`),
  and their values agree in every strict 2-category (`eh`, from `scalar_comm`: endomorphisms of
  `𝟙` commute in any bicategory).
- Resolution of `m ; m`, `(f m) ; m` and a rejected code, by kernel `decide`.

## 8. Degeneracies and the resolution theorem

Local typing is invariant under the permitted degeneracies (identity levels and weak units).
Resolution reads codes exactly. `Tests/Internal/EvalResolve.lean` checks two examples by kernel
`decide`:

- `m` followed by an identity cospan `⟨[], []⟩` is checked and locally typed. `resolve` (one
  event per height) rejects it. `resolveH` reads the identity cospan as the empty height and
  accepts it.
- `m` on the word `f · u · f`, where `u = ⟨.id, .id⟩` is a weak unit and the cone of `m` covers
  all three cospans, is checked and locally typed, but neither `resolve` nor `resolveH` accepts
  it. Its cospan is not a shifted atomic cone.

So "every checked, locally typed 2-diagram resolves" is false for exact resolution. The
resolution theorem is stated for `resolveH`, for diagrams with no weak unit under a cone. A
diagram with weak units under its cones has to be evaluated through its normal form. In the test
presentations the atomic cones have no weak units (`id x` is the empty word).

**The assembly** (`Eval/Resolve.lean`). A height *splits* its slice (`Split a b w es`) when its
events sit left to right on disjoint blocks of `w`. Each block is its generator's declared
source, starting at the start point of that source, and the words between blocks are typed.
A split height is typed when applied right to left, and it replaces each block by its declared
target (`Split.seqOK`). The proof shifts the events right of the first block with the whiskering
lemmas (`seqOK_whisker`, `seqApply_whisker`). It then places the first event by
`evOK_of_split`. An `HChain` is a list of cospans, each of which reads as a height whose merged
code is the cospan and which splits its slice. `resolveH` succeeds on an `HChain`
(`resolveH_of_chain`), and a checked cell whose cospans form one resolves
(`Cell.resolveH?_isSome`). Two presentation checks, decided like `taggedB`, supply the parts
that do not depend on the diagram. `bdTypedB` checks that the declared boundaries of each
2-generator are typed words with common ends. `atomBdryB` checks that each atomic 2-cone is one
forward and one backward cone at offset `0` over the declared source and target.

**The resolution theorem** (`Eval/ResolveTyped.lean`, `hchain_of_typed`). Over a presentation
that is `Resolvable` (label-lawful, atomic cones normal and not degenerate, and the decided
checks `bdTypedB`, `atomBdryB`, `atom1LetterB`, `atomConeB`), the cospans of a checked, locally
typed 2-diagram with no weak unit in any slice form an `HChain`. So `resolveH` succeeds on every
such 2-cell (`Cell.resolveH?_isSome_of_typed`; `unitFree` decides the side condition). The
typing content is K2's: each forward cone is the atomic cone of its generator, with its partner
at the same position of the backward leg (`cone_atomic`); both legs have the same number of
cones (`cone_count`); every cospan of a regular slice is a weak unit or the atomic 1-cone of its
generator (`slice_word`). The geometry has three steps.
- *Typed slices* (`wEnd_slice`). The checker walks a 1-diagram point by point, and a letter
  `x → g ← y` is applied at the point `x` and leaves the point `y`. So consecutive letters meet,
  and the prefix of length `n` of a slice ends at its point of height `2 n`.
- *Placement* (`placed_of_splice`). `spliceFwd` puts the target of each forward cone into the
  singular slice, and `spliceBwd` takes the target of each backward cone out of it. Cone targets
  raise a 2-generator and the letters of the regular slices do not (`RaisesTwo`), so the `q`-th
  cone target is found at the same position from both sides. The two legs then split their
  slices into the same gaps (`Placed`): forward indices are offsets in the source slice,
  backward indices offsets in the target slice, which are the offsets `heightCode` uses.
- *Heights* (`height_of_placed`). Placed atomic cones read as events whose merged code is the
  cospan, split the slice, and produce the next slice. A block starts at the start point of its
  generator's declared source because the checked cone's target leg starts at the point of the
  slice at its index, and `atomConeB` checks that the atomic cone's leg starts at the declared
  source point.

## 8a. N4 equivalence on normal codes

`Eval/Normal.lean`. A checked 2-code with no weak unit in any slice and no identity level
`⟨[], []⟩` (`levelFree`) decodes to a dense diagram that is unit-free in every dimension
(`uf2_dec`). The legs of a level decode to identities only if both cone lists are empty, by
injectivity of decoding on checked rewrites. Unit-free diagrams are their own normal forms
(`nf_of_uf`). K2's normal form `nf` is N4's `nfZ` (`nfZ_eq_nf`, from
`normZ_rigid_eq_normalizeZ`). So two such codes with `Equivalent` decodings have equal
decodings, and decoding is injective on checked codes, so they are equal (`eq_of_equivalent`).
On a tagged presentation, equal codes have equal evaluation (`evalCellH_eq_of_equivalent`).

On this class N4 equivalence is equality of codes, and evaluation identifies more. The
interchanger on `f f f f` has equal values in every strict 2-category, and its two sides are not
`Equivalent` (`Tests/Internal/EvalNormal.lean`). The five relations of PLAN §2.2 stay apart here.

## 8b. Identity levels

`Eval/IdLevel.lean`. An identity level is a cospan `⟨[], []⟩` of a 2-code. Both legs are the
identity rewrite, so the slices of a code with an identity level are those of the code without
it, with the slice at the level repeated twice (`slicesAux_idLevel`). Removing the level keeps
the check (`drop_idLevel`). On dense diagrams, the map that skips the inserted height, with
identity components, is a top-level degeneracy (`insDeg_topDeg`), so the two decodings have the
same normal form (`nf_deg`).

On a tagged presentation an identity level is the code of the empty height only
(`heightsCode_dropLevel`). The empty height applies no event, so a resolution of the cell with
the level gives a resolution of the cell without it, with the same events and the same value
(`evalCellH_heq_of_flat`, `Cell.dropLevel`). Removing every level gives a level-free cell
(`Cell.dropLevels`). With §8a: N4 equivalence implies equal evaluation for checked cells with no
weak unit in any slice (`evalCellH_eq_of_equivalent_unitFree`).

## 8c. Deleting a weak-unit strand

`Eval/Unit1.lean`, `Eval/Unit2.lean`, `Eval/UnitDec.lean`. Let `u0 = ⟨id, id⟩` be the weak unit
of a 1-diagram. Suppose no cone of a checked 2-code has `u0` in its source block or as its
target (`AvoidD`). Then a weak unit in the source slice is never consumed or produced, so it is a
strand through every slice. `erase2` deletes the strand: each cone to the right of the unit
moves one place left (`dropC`), at the position of the unit in the slice the cone reads
(`pos2`). The result is checked (`check_erase2`) and has the target with the unit deleted
(`walkEnd_erase2`). Each slice is the slice of the original code with the unit deleted
(`slices_erase2`, `Marked`).

On dense diagrams, inserting the unit into one 1-diagram is a top-level degeneracy
(`marked_topDeg`), and it commutes with the decoded legs (`dec_square`). These assemble into a
degeneracy of 2-diagrams (`strandDeg`, `strandDeg_deg`). Its singular map is the identity, and
its components insert the unit into every slice. So the two decodings have the same normal form
(`nf_erase2`).

The presentation check `BdUnitFree`/`bdUnitFreeB` (sound: `bdUnitFree_of_bdUnitFreeB`) says
that no declared source or target of a 2-generator contains the weak unit. Under `AtomBdry`, the
cones of a resolved code are shifted atomic cones, so then they avoid the unit.

**Support boundary: a weak unit under a cone.** A checked code can stretch a cone over a weak
unit even when the presentation passes `bdUnitFreeB`. `dUnit` in
`Tests/Internal/EvalResolve.lean` is an example: `m` applied to `f · u · f`. Such a code is
outside `AvoidD` and has no resolution (`resolveH` rejects it). Nothing here evaluates it or
deletes its unit. Its value would have to come from its normal form.

## 8d. Resolved cells with weak units

`Eval/Unit3.lean`, `Eval/Unit4.lean`, `Eval/Unit5.lean`. Assume `BdUnitFree`, `AtomBdry` and
`AtomCone`. Then the cones of a resolved code are shifted atomic cones, and they avoid the weak
unit (`heightAux_avoid`).

*Words.* The weak unit reads as the letter `.unit`, whose value is an identity, so deleting it
keeps end points and values (`wEnd_unit`, `Gens1.evalW_unit`). Consider an event on a word with a
unit at `p`. Its block lies on one side of the unit (`evOK_unit`). With the unit deleted, the
event keeps its offset on the left and moves one place left on the right (`erE`), and the unit
moves by the change of length (`erP`). So an event list with the unit deleted (`erEv`) is typed,
has the result with the unit deleted (`seqOK_unit`), and has the same value (`Gens2.evalSeq_unit`).

*Heights.* The events of a height lie left to right on disjoint blocks (`spliceFwd_sorted`,
`sortedE_of`), each on one side of the unit (`spliceFwd_side`, `sideE_of`). Deleting the unit
from the flat list is therefore deleting it in each height at the unit's position in the
source word of the height (`erEv_height`). The legs place the unit at one singular position
(`slices_erase2`). So each event is on the same side of the unit in the source and in the target
(`agree_of_posF`). The code of the height with the unit deleted is then the code with the
strand deleted (`heightAux_drop`). Over all heights this gives `heights_erase2`.

*Cells.* A resolved cell with a weak unit in its source word gives a resolved cell with the
strand deleted. It has the same value and its decoding has the same normal form (`Cell.dropUnit`,
with `nf_erase2`). If the unit is the first in the source, its strand ends at the first unit of
the target, so two cells with the same boundary give cells with the same boundary. If the source
has no weak unit, no slice does (`slices_nomem`, `unitFree_of_resolved`). By induction on the
units of the source: **N4 equivalence implies equal evaluation for resolved cells with weak units
in their slices** (`evalCellH_eq_of_equivalent_units`). `Tests/Internal/EvalResolve.lean` has a
checked, resolved code with a unit strand beside a cone (`dBeside`).

## 8e. Encoding dense diagrams as codes

`Eval/Encode.lean`, `Eval/EncodeM.lean`. Normal forms are dense diagrams over the label level.
To evaluate them they are encoded back as codes.

*Dimension zero.* `enc0 (a, l, b)` is `Rew0.id` when `a = b` and `Rew0.step a b l` otherwise. On
valid morphisms it inverts `dec0M` (`dec0M_enc0`).

*Dimension one.* `enc1 X` has source the first regular point of `X` and one cospan
`⟨enc0 fwdⱼ, enc0 bwdⱼ⟩` per singular height (`encCs`). Each encoded leg applies, so the slices
are the points of `X` (`slicesAux_ilv`, `slices_enc1`). On valid zigzags decoding inverts the
encoding (`decD_enc1`).

*Maps.* A dense map `F` cuts its source at the Wraith dual of its singular map (`cut`): the
fibre over target height `i` is the block between `cut F i` and `cut F (i + 1)`. The dense form
`bodies F` has one cone body per target height. Its source is the encoded block and its target
is the encoded target cospan. Its singular witnesses are the encoded singular components of the
block. Its regular witnesses are `fwd ≫ singC` inside the block, with the target legs at the ends
(`bodyReg`). `encM1 F` is `denseToSparse` of the bodies. The bodies cover the source
(`bodies_source`), and an identity body has the canonical regular witnesses (`bodies_rep`), so
dense to sparse to dense is lossless. Splicing the bodies gives their targets (`spliceFwd_dense`,
`bodies_target`). The block widths are the fibre sizes of the singular map (`bodies_widths`), so
the decoded singular map is the given one (`bodiesMap_eq_ofFn`). Decoded regular components are
identities, so the round trip needs a globular map. On valid globular maps decoding inverts the
encoding (`decR_encM1`). `Tests/Internal/EvalEncode.lean` checks the other round trip on a word
and a leg (kernel `decide`).

*Dimension two.* `enc2 X` has source the encoded first regular slice and one cospan
`⟨encM1 fwdⱼ, encM1 bwdⱼ⟩` per singular height (`encCs2`). Splicing the bodies of a map backward
gives their sources (`spliceBwd_dense`). So the encoding of a valid globular map applies forward
to the encoded source and backward to the encoded target (`fwd_encM1`, `bwd_encM1`), and the slices
of `enc2 X` are the encoded slices of `X` (`slices_enc2`). On valid zigzags with globular legs
(`LegsGlobular`) decoding inverts the encoding (`decD_enc2`).

*Normal forms.* `Eval/NfGlob.lean`. HRV's normalisation invariant holds for the label level
(`labGlob_inv`, from `GlobInv.iter`), so the normal form of a globular diagram is globular
(`nf_glob`). Decoded legs have identity regular components, so a decoded 2-code is globular
(`glob_of_decD`) and the legs of its normal form are globular (`nf_legsGlobular`). The normal form
of a checked 2-code is therefore the decoding of its encoding (`decD_enc2_nf`). By K2's
`localTyped_iff_nf`, the encoded normal form is locally typed exactly when the code is
(`enc2_nf_spec`).

*Checked encodings.* `Eval/EncodeCheck.lean`. Encoded valid morphisms check from their source
(`checkR0_enc0`). Over a lawful label table the encoding of a composite is the composite of the
encodings (`comp0_enc0`). A valid zigzag encodes to a checked 1-code (`checkD1_enc1`). Each cone
of `encM1 F` is a non-identity dense body at its cut point (`mem_conesOf_compress`). Its
witnesses form a `Chain` (`chain_of_fun`), because the fibre of the singular map is the block
(`sing_of_cut`). The cone equations are HRV's `left`, `inner` and `right` with identity regular
components, and over an empty fibre `empty` makes the two target legs equal. So a valid globular
map encodes to a checked 1-rewrite with the encoded target as codomain (`checkR1_encM1`). A valid
2-diagram with globular legs encodes to a checked 2-code (`check_enc2`). In particular the encoded
normal form of a checked 2-code is checked (`check_enc2_nf`).

## 8f. Evaluation through the normal form

`Eval/EvalNF.lean`. `nfCode d` is the encoded normal form of a 2-code. An `NFRes c` is the encoded
normal form of the cell `c` as a resolved cell, and `evalNF` is its value.

- *Existence* (`Cell.nfRes?_isSome`). Assume the presentation is `Resolvable`, the cell is locally
  typed, and it satisfies `RegMin`: the regular points of its regular slices are 0-cells
  (`regMinB`, decided). Then `Cell.nfRes?` finds one. The encoding is checked (§8e), typed with
  the code (`enc2_nf_spec`), and has no weak unit in any slice (`unitFree_enc2_nf`, §8g), so the
  resolution theorem applies.
- *Agreement* (`evalNF_heq_evalCellH`). Assume a resolved cell over a tagged presentation with
  `BdUnitFree`, `AtomBdry` and `AtomCone`. Then `evalNF` is the cell's value, as `HEq`. The two
  boundaries differ by weak units, which evaluate to identities. Weak units are dropped from both
  cells (`Cell.toUnitFree`). Unit-free resolved cells with equal normal forms have equal codes,
  whatever their stated boundaries (`evalCellH_heq_of_nf_gen`). The normal form is idempotent
  (`nf_nf2`).
- *Locally typed cells* (`Cell.nfRes?_isSome_typed`). `RegMin` follows from local typing
  (`regMin_of_localTyped`, K2), so every locally typed cell over a `Resolvable` presentation has
  a resolved encoded normal form `Cell.nfResT` and a value `evalNFT`. Agreement and invariance
  hold for it (`evalNFT_heq_evalCellH`, `evalNFT_heq_of_equivalent`).
- *Invariance* (`evalNF_heq_of_equivalent`). N4-equivalent cells have the same encoded normal
  form, and so the same `evalNF`. This holds over tagged presentations, with no condition on weak
  units (`evalCellH_heq_of_code`).

`Tests/Internal/EvalResolve.lean` covers a cone over a weak unit. `dUnit` does not resolve, but its
encoded normal form is `m` and it has an `NFRes` (`dUnit_nfRes`).

## 8g. Normal forms have no weak unit

`Typing/RegMin.lean`, `Typing/UnitDel.lean`, `Typing/UnitDelM.lean`, `Typing/UnitDel2.lean`.

- *The hypothesis.* `RegMinD N`: every regular point of every regular slice of `N` is a 0-cell.
  `RegMin d` asks it of the decoding of `d`. It is needed: the 2-code of
  `Tests/Internal/EvalRegMin.lean` is checked and is its own normal form, but has a weak unit in a
  slice. Its slice `f → f ← x → f ← f` has the 1-cell `f` as a regular point, and maps onto the
  weak unit on `f`.
- *Slices.* `unitDel A` deletes the weak units of a 1-diagram. Regular points are constant
  across a run of units (`reg_run`). `unitIns A : unitDel A → A` re-inserts them and is a
  degeneracy (`unitIns_deg`).
- *Legs.* Let `F : A → B` be a valid globular map whose target has 0-cells as regular points.
  Over a weak unit of `B` lie only weak units of `A`, since a morphism into a 0-cell is an
  identity (`fibre_unit`). So `F` restricts to `unitDelM F : unitDel A → unitDel B`
  (`unitDelM_ok`). Its HRV conditions chain those of `F` through the deleted units. An empty
  fibre of `unitDelM F` over a nonempty fibre of units is an absorbed strand: the two legs of the
  target agree (`absorbed`). Re-inserting commutes with deleting (`unitDelM_nat`).
- *2-diagrams.* For `N` valid with globular legs and `RegMinD`, `unitIns2 N : unitDel2 N → N` is
  a degeneracy (`unitIns2_deg`), so `nf N = nf (unitDel2 N)`. If `N` is normal, the
  normalisation of `unitDel2 N` is a degeneracy `N → unitDel2 N` into slices without units.
  Its components are identities (`rigid_iter`), so the slices of `N` have no weak unit
  (`slices_uf_of_normal`). The normal form keeps `RegMinD` (`regMinD_nf`), and its legs are
  globular, so the encoded normal form passes `unitFree` (`unitFree_enc2_nf`).

## 8h. Gray categories

`Eval/Gray.lean`. The stated models in dimension 3 are Gray categories (Gordon–Power–Street).
Dorn's associative 3-categories are unbiased Gray categories (`anc.tex` 9769–10064). Mathlib
has no Gray categories, and a Mathlib `Bicategory` satisfies the interchange law
(`whisker_exchange`), so it cannot hold the 2-cells.

`GrayCategory B` is a mixin on a Mathlib category `B`, whose 1-cells compose strictly. It has
these parts.
- Each hom `a ⟶ b` is a strict 2-category, a Mathlib `Bicategory` with `Bicategory.Strict`.
  Its 1-morphisms are the 2-cells of `B` and its 2-morphisms are the 3-cells. Vertical
  composition of 2-cells, composition of 3-cells, and whiskering of 3-cells by 2-cells
  (`◁`, `▷`) happen there, and the interchange law holds there.
- Whiskering by a 1-cell, on 2-cells (`f ⊲ η`, `η ⊳ g`) and on 3-cells (`f ⊲₃ Θ`, `Θ ⊳₃ g`), is
  a strict 2-functor between hom 2-categories. It is strictly associative and unital in the
  1-cell. The equations carry `eqToHom` for the associativity and units of `B`, the way
  `Bicategory.Strict` states them.
- The interchanger `interchange α β : α ⊳ g ≫ f' ⊲ β ≅ f ⊲ β ≫ α ⊳ g'` is an invertible 3-cell.
  It is natural in `α` and in `β`, it is compatible with vertical composition in each variable,
  and it is compatible with whiskering by 1-cells on the left, in the middle and on the right.

The unit laws are theorems, not axioms. The interchanger with an identity on either side is an
identity (`interchange_id_left`, `interchange_id_right`). The composition axiom at `𝟙 ≫ 𝟙` makes
the interchanger idempotent up to transport, and an invertible idempotent is an identity. This
is Dorn's observation that strict unitality forces `𝔐(ir_{α,id}) = id`.

**Relation to Mathlib.** A strict 2-category (`Bicategory` with `Bicategory.Strict`) gives a Gray
category `StrictGray B` (a type synonym). Its 3-cells are equalities of 2-cells
(`thinBicategory` on each hom). Its interchanger is the identity given by `whisker_exchange`
(`StrictGray.interchange_hom`). Every Gray axiom holds because 3-cells are proofs of equalities.
So models in strict 2-categories (§2, `Model2`) are the special case with identity interchangers.

## 8i. Models in dimension 3

`Eval/GrayEval.lean`, `Eval/Model3.lean`.

*2-diagrams.* `Gens2G` assigns the 2-generators to 2-cells of a Gray category on their declared
boundaries, as `Gens2` does in a strict 2-category. An event is its generator whiskered by the
values of its prefix and suffix (`⊲`, `⊳`), and an event list is the vertical composite
(`Gens2G.evalSeq`). No interchange law is used, so the value depends on the order of the events.
The composition law (`evalSeq_append`) and the whiskering coherence law (`evalSeq_whisker`) hold
as in a strict 2-category; their proofs use only the strict whiskering laws. In `StrictGray B`
the values are those of `Gens2` in `B` (`Gens2.evalSeq_toGray`).

*3-generators.* `bd3Ev?` reads the declared boundary of a 3-generator as two lists of heights on
its declared source word, with `resolveH` (§8zc; originally `resolve`, one event per height).
Each list of heights gives an event list, each height right to left (`Bd3.es = flat Bd3.hs`).
`Gens3` assigns each 3-generator a 3-cell between the values of its two event lists, both ending
at the same word (`evalSeqTo`).

*3-events.* A 3-event `(j, k, i)` on an event list `E` replaces the events of `E` from position
`j` that are the source events of `i` shifted by `k`, with the target events shifted by `k`
(`ev3OK`, `ev3Apply`). The word they act on has the declared source word at offset `k`. Its code
is the atomic cospan of `i` shifted by `[j, k]` (`ev3Code`). Its value is the generator in
context (`evalEv3`). It is whiskered by the values of the words left and right of the block
(`⊲₃`, `⊳₃`), then composed in the hom 2-category with the values of the events before and after
(`◁`, `▷`; `ctx₃`). `evalSeqTo_ctx` makes this a 3-cell between the values of `E` and of the
new list. It states that the events before, the shifted events, and the events after have the
value of the shifted events in context. Its proof is `evalSeq_append` and `evalSeq_whisker`. A
list of 3-events is the vertical composite (`evalSeq3`).

*Models.* `Model3` holds the relations in dimensions 1–3 as equations, and every 4-dimensional
declaration as an equation between the values of two lists of 3-events that form its sides.
Its 3-relations (`rel3`) are stated on resolutions into heights, as `eq3`. A 2-dimensional
model in a strict 2-category gives a 3-dimensional model in its Gray category
(`Model2.toModel3`). There the 3-generators are the equations `eq3`, and the 4-dimensional
declarations hold because 3-cells are equalities.

**Support boundary.** Only 3-generators are 3-events. A homotopy.io 3-diagram also has
interchanger steps, singular heights whose cone swaps two events. Reading those as `ι` is the
next step.

## 8j. Reading 3-diagrams

`Eval/Resolve3.lean`.

A cospan of a 3-diagram is read as a 3-event by `readEv3`: its single forward cone gives the
event position `j`, and the event read off that cone's target cospan gives the letter offset
`k` and the generator. `decodeEv3` keeps the reading only if its code (`ev3Code`) is exactly the
cospan. `resolve3` decodes the cospans in order, starting from the event list of the source
2-diagram, and checks each 3-event against the current list (`ev3OK`) before applying it. It is
sound: the 3-events are typed and form the code (`resolve3_sound`).

A presentation is tagged in dimension 3 (`Tagged3`, decided by `tagged3B`) when every atomic
3-cone reads as its own generator at `(0, 0)`. Then the code of a 3-event determines it
(`readEv3_ev3Code`, since reading commutes with shifting, `readEv3_shift`), codes determine
lists of 3-events (`seq3Code_inj`), and resolution is complete: every typed list of 3-events is
found from its code (`resolve3_complete`).

A resolution of a checked 3-cell `s ⇛ t` (`Resolution3`, found by `Cell.resolve3?`) is the
event list of `s`, a typed list of 3-events forming the cell's code, and the requirement that
the resulting event list is a code of `t`. On a presentation tagged in dimensions 2 and 3 there
is at most one (`Resolution3.ext_tagged`). Its value in a `Gens3` is `evalSeq3` (`evalCell3`),
and it does not depend on the resolution (`evalCell3_unique`).

**Support boundary.** A cospan is read only as a 3-generator applied in context. Interchanger
steps are read by `resolve3H` (§8l). 3-generators whose boundary has a height of several events
do not resolve.

## 8k. Interchangers and contractions

`Eval/Ichg.lean`, `Eval/Ctr.lean`.

*The interchanger on events.* In a Gray category two consecutive disjoint events do not commute;
the two orders differ by the interchanger. On a word cut as `U s₁ M s₂ V` (`Five`), the event
`i₁` on `s₁` followed by `i₂` on `s₂` has the value `(α ⊳ S₂ ≫ f' ⊲ θ) ⊳ V` up to
reassociation, where `α = (U ⊲ η) ⊳ M`, `η` and `θ` are the generators and `f' = (U ≫ T₁) ≫ M`
(`Gens2G.pair₁`). The other order has the value `(f ⊲ θ ≫ α ⊳ T₂) ⊳ V` (`Gens2G.pair₂`).
These are the source and target of `interchange α θ` whiskered by `V`, so the two orders are
related by an invertible 3-cell (`Gens2G.ichg`). With event lists before and after, it is
whiskered by their values in the hom 2-category (`Gens2G.ichgIn`). The proofs of the two value
equations normalise both sides with the strict whiskering laws of a Gray category
(`grayPair₁`, `grayPair₂`).

*Contractions.* A contraction (`Ctr`) takes the one-event heights at positions `j` and `j + 1`
of a 2-diagram to one height `[x, y]`, with `x` left of `y` and both offsets in the source word
of the merged height. If the left event comes first, the two heights are `[x]` and `[y']`, where
`y'` is `y` moved by the change of length of `x` (`Ctr.y'`). Otherwise they are `[y]` and `[x]`.
`Ctr.OK` asks that the heights are typed, that the two at `j` are these, and that the source
blocks of `x` and `y` are disjoint. The merged heights are typed and end at the same word
(`Ctr.OK.apply_ok`, `Ctr.OK.apply_tgt`).

The code of a contraction (`Ctr.code`) is one cone at position `j` of a 3-diagram. Its source is
the codes of the two heights and its target is the merged height (`heightCode`). Its singular
witnesses insert the other event into each source height's singular slice. Its middle regular
witness has one event done and the other not. This is the code homotopy.io's contraction
produces: it equals K4's `contractBase` on two beads and on two applications of a generator
with a two-letter source, in both orders, and the hand-written `EH` contractions
(`Tests/Internal/EvalCtr.lean`).

*Values.* A height with several events is evaluated in its canonical order, right to left
(`flat`). A contraction gets the value that reorders its two events into that order
(`Gens2G.ctrIso`, an invertible 3-cell). If the left event comes first, the source order is
left then right, and the value is the interchanger in context. If the right event comes first,
the source order is already the canonical one, and the value is an identity. The cut of the
word into five parts is a proposition (`Ctr.OK.five`); `ctrIso` picks one by choice. Every cut has
the same parts, since they are fixed by the event offsets.

**Support boundary.** A contraction merges two one-event heights. Contractions of more than two
heights, of heights with several events, and contractions that also change the events (cones
whose target is not the merged height) are not read.

## 8l. Reading 3-diagrams with interchanger steps

`Eval/Resolve3H.lean`. *Superseded by §8q*: the steps described here (`gen`, and `cosp` with
`Option Ctr` legs) are now special cases of the cospan steps of §8p, and were removed. The
history is kept for the values: a contraction leg was `ctrIso` (`Eval.Ctr`, still present).

The regular slices of a homotopy.io 3-diagram are lists of heights, since an interchanger passes
through a slice with two events at one height. A step (`Step3`) is either a 3-generator applied
in context (`gen`), or a cospan whose legs are each an identity or a contraction (`cosp f g`).
In a cospan, the forward leg `f` contracts the regular slice below into the singular slice, and
the backward leg `g` contracts the regular slice above into it. The slice above is computed by
undoing `g` (`legUnapply`), and the step is typed when both legs are typed and meet at the
singular slice (`Step3.OK`). A 3-generator acts only on heights of one event each, read as an
event list (`events?`). An interchanger is a cospan with both legs contractions, or a
contraction followed by an expansion in two cospans (`EH`'s half braid).

*Values.* A leg has the value of its contraction (`Gens2G.legIso`, an identity for an identity
leg). A cospan has the value of its forward leg followed by the inverse of the value of its
backward leg, and a 3-generator has its value in context (`Gens3.evalStep`). A list of steps is
the vertical composite (`Gens3.evalSteps`). In `EH`, the half braid is the interchanger of `a`
and `b` followed by an identity.

*Reading.* `decodeStep` reads a cospan as a 3-generator (`decodeEv3`), or else reads each leg:
an identity rewrite, or a single cone whose target height has two events (`readCtr`). The order
of the two events is the left event first if that code is the rewrite, and the right event first
otherwise. The reading is kept only if its code is exactly the cospan. On a presentation tagged
in dimensions 2 and 3, a typed step is read off its code (`decodeStep_code`). A contraction code
is not a 3-generator code, since its target height has two forward cones. The two orders of a
contraction have different codes, since their first singular witnesses insert the right event
after the left one's source, or the left event at its own offset (`code_lf_ne`).

`resolve3H` decodes the cospans in order from the heights of the source 2-diagram and checks
each step. It is sound, and complete on tagged presentations (`resolve3H_sound`,
`resolve3H_complete`). A resolution of a checked 3-cell (`Resolution3H`, found by
`Cell.resolve3H?`) is the heights of its source (`resolveH`), typed steps forming its code, and
the requirement that the final heights code its target. On a presentation tagged in dimensions 2
and 3 there is at most one (`Resolution3H.ext_tagged`), so the value `evalCell3H` depends only on
the cell (`evalCell3H_unique`).

**Support boundary.** A cell has a value when it resolves. The steps read are 3-generators on
heights of one event each, and legs that contract two one-event heights. Every checked 3-cell
resolving, contractions of more heights, and 3-generators beside a height of several events are
open.

## 8m. Gray coherence for interchangers of events

`Eval/GrayCoh.lean`.

In a strict 2-category, two composites of interchangers between the same orders of disjoint
events are equal, since every interchanger there is an identity. In a Gray category they are
invertible 3-cells, and coherence becomes a theorem. Matsumoto's theorem reduces it to two
local relations: swaps at far-apart positions commute, and three events satisfy the braid
relation. Both are proved here, for blocks of events as well as single events.

*The block interchanger* (`Gens2G.blk`). Take the word `U S R`, where `S` is the declared source
of a 2-generator `i`, and a list `L` of events on `R`. The event `(|U|, i)` can come first and
then `L`, shifted past `U T` (`ord1`). Or `L` comes first, shifted past `U S`, and then the
event (`ord2`). Both orders end at `U T Z`. Their values are the two sides of the Gray
interchanger of the event's 2-cell, whiskered by `U`, with the value of `L` (`val₁`, `val₂`).
The block interchanger is that interchanger, transported between the two values. The single
swap of two events is the case where `L` has one event.

*Composition* (`Gens2G.blk_append`). The block interchanger of `L₁ ++ L₂` is the block
interchanger of `L₁`, whiskered by the value of `L₂`, followed by the block interchanger of `L₂`,
whiskered by the value of `L₁`. This is `interchange_comp_right`.

*Naturality* (`Gens2G.blk_nat`). Let `Φ` be a 3-cell between the values of two lists `L` and `L'`
on `R` with the same end. It can be lifted past a left context (`liftL`), here past the event's
target or its source. The two lifts commute with the block interchangers of `L` and `L'`. This
is `interchange_naturality_right`.

*Braid* (`Gens2G.blk_braid`). Take two blocks `L₁ ++ L₂` and `L₁' ++ L₂'` and a 3-cell `Φ` from
the first to the second. Applying `blk_append` to both sides of `blk_nat` gives the hexagon:

- moving the event past `L₁` and then past `L₂`, then applying `Φ` below it, equals
- applying `Φ` above it, then moving the event past `L₁'` and then past `L₂'`.

With single events, and `Φ` the block interchanger of those two events on `R`, this is the
three-event Yang–Baxter relation. `Tests/Internal/EvalGrayCoh.lean` instantiates it on `EH`.

*Far-apart 3-cells commute* (`Gens2G.far_comm`). Take 3-cells on two stretches `X` and `Y` of
an event list `E₁ X C Y E₃`. In an event context (`inCtx`) they can be applied in either
order, with equal results. This is `whisker_exchange` in the hom 2-category, which is strict.

*Method.* Each relation is first proved in an arbitrary Gray category or strict 2-category
(`gray_blk_cons`, `gray_blk_nat`, `strict_far_comm`). There, the value of each event list is a
variable with a defining equation, so `subst` eliminates every transport between words. The
event-level statements then instantiate these with `val₁`, `val₂`, `valE` and `valL`. Every
statement is about 3-cells between the values (`evalSeqTo`) of the event lists.

**Support boundary.** The general statement, that any two reduced swap paths between the same
orders have equal values, is not formalised: it would need Matsumoto's theorem for the
symmetric group. The values of contractions use a fixed path (`Ctr`, and the general contraction
legs to come). These relations are the local moves that relate any two such paths. The main
theorem does not need the general statement. On a tagged presentation a checked 3-cell has at
most one resolution (`Resolution3H.ext_tagged`), and each contraction or merge leg has the value
of one fixed path, so no two paths are ever compared.

## 8n. Merge cones

`Eval/CtrG.lean`.

A cone of a leg of a typed homotopy.io 3-diagram merges several consecutive heights of a regular
slice into one height of the singular slice. Neighbourhoods restrict horizontally, so the cone
can do more than contract. Each event of the merged height is either a *passive* 2-event
carried over from one source height, or the apex of a 3-cell whose source events lie on several
source heights. The heights may interleave: a 3-cell's heights need not be consecutive, one
source height can carry events of several items, and several 3-cells can share a cone. A
contraction (`Ctr`) has only passive events. An atomic 3-cone shifted (`ev3Code`) has one 3-cell
and nothing else.

*Data* (`MergeG`). The cone index `j`, the number `n` of source heights, the leg (`back`), and
the items left to right (`MItem`). Each item is at its offset in `W₀`, the source word of the
cone. A passive event `ev off i h` is on source height `h`. The `m`-th declared source height of
a 3-cell `cell off g hts` (`Bd3.hs`, which may hold several events) is part of the source height
`hts[m]`. The source heights are computed from the items, not given (`MergeG.src`).
`MergeG.gens` lists the 3-cells.

*Pieces* (`MItem.piece`). Each item is a local cone with local heights (`MPiece.lh`, one list of
events per local source height; `MPiece.evs = flat lh`). A passive event with cospan `c` is the
trivial cone with source `[c]`, target `c`, `reg = [c.fwd, c.bwd]`, `sing = [id]` and the one
local height `[(0, i)]`. A 3-cell is the forward cone of its atomic 3-cone, with local heights
`hs`, or in a backward leg the backward cone, with `hs'`. Local lengths: `eLen e` after `e` local
events, `regLen m = eLen (evc m)` after the first `m` local heights, and `singLen m`, where the
block of each event of the local height `m` is one letter.

*Code* (`MergeG.cone`). Every witness is the pieces' local witnesses side by side (`splice`).
Each is shifted to its offset in the witness's source slice, which is its offset in `W₀` plus
the change of length of the pieces to its left.

- At the regular slice `k`, a piece at stage `m` (that many of its local heights below `k`)
  contributes `reg[m]`.
- At the singular slice of height `k`, it contributes `sing[m]` if `k` is its own height, and
  `reg[m]` otherwise.
- The target is the pieces' targets side by side.
- The source is `heightsCode` of the computed source heights.

For two passive events this is `Ctr.code` (`Ctr.code_toMergeG`).

*Disjoint* (`MergeG.Disjoint`), a decidable condition:

- every item is well formed;
- the blocks in `W₀` are disjoint and left to right;
- each item's heights increase, one per local height, and are below `n`;
- every source height carries an event.

K2's `cone3_classify` produces a disjoint merge cone for every cone of a checked, locally typed
3-diagram.

*Comparison with K4* (`Tests/Internal/EvalCtrG.lean`). The code agrees with:

- `contractBase` on three heights in both orders, with sources of two letters, at index `1`, and
  on a height of two events next to a height of one;
- `ev3Code` in both legs, including the associator with two source heights;
- `contractIn` through the singular slice of a 3-cell applied beside a bead, in both legs.

*Canonical orders* (`MergeG.canon`, `canon'`, `cells`). In `canon` the items are applied right
to left at their offsets in `W₀`, each 3-cell's declared source events contiguous. In `canon'`
each 3-cell's target events replace its source events. The 3-cells as 3-events take `canon` to
`canon'`.

## 8o. The value of a merge cospan

`Eval/GSort.lean`, `Eval/MergeVal.lean`.

A cospan whose legs are one merge cone each, `m` forward and `m'` backward at the same index,
replaces the source heights of `m` by those of `m'`. Its singular slice holds the 3-cells'
apexes, so it has no value of its own. The value goes through the canonical orders:

  flat (src m) → canon m → canon' m = canon m' ← flat (src m')

*Reorderings* (`Gens2G.GSteps`). A reordering of `es` into `es'` on `w`: if `es` is typed, so is
`es'`, with the same final word, and there is an invertible 3-cell between the values. They
compose, extend by events before and after (`pre`, `cons`, `app`), and include the swap of two
consecutive disjoint events (`swap`, the interchanger in context `ichgIn`).

*The sort* (`insK`, `sortK`, `sortSteps`). Insertion sort by decreasing key. It is stable: events
with equal keys keep their order. Inserting an event moves it past each event of larger key,
which must lie right of the inserted event's target block. `InsOK`/`SortOK` say so, and are
decidable. Under `SortOK` every intermediate list is typed, by `swap_ok`. This is the sort-typing
lemma. It carries no disjointness hypothesis on the events, because each swap checks its own.

*Keys* (`heightAtK`, `MergeG.srcK`). The flat source order, with each event keyed by the
position of its item. Sorting it puts the items right to left, and each 3-cell's events in their
height order, which is their declared order. `MergeG.Sorts` says the sort is valid and ends at
`canon` (decidable).

*Typed merge cospans* (`MCospOK`), a decidable structure. The forward cone is at its index; the
index of the backward cone is not used (with several cones per leg it differs, §8p). The cones
are in the right legs. The source heights of `m` are the heights at that index. Both sorts are
valid. The 3-cells are typed on `canon m` over the word below the cone, and end at `canon m'`.
The heights after the cospan (`mNext`) are typed and end at the same word (`tgt`, so that the
typing lemmas need no Gray model).

*Value* (`Gens3.mergeVal`). The sort of `m`, the 3-cells (`evalSeq3`), and the inverse of the
sort of `m'`, in the context of the heights below and above the cone (`inCtx`). The code is
`mCode`.

*Test* (`Tests/Internal/EvalMergeVal.lean`). θ beside a bead: the contracted cospan of `genD` is
`mCode` of two merge cones. It is typed, and its sort moves the bead past θ's source event.
With the associator on heights 0 and 2 and a passive `m` on height 1, the sort is valid.

**Support boundary.** The sort and 3-cell conditions are checked, not derived. That they hold
for every cone of a checked, locally typed 3-diagram is part of the resolution theorem. Merge
cospans are steps since §8p/§8q.

## 8p. Cospans with several cones per leg

`Eval/MergeSeg.lean`.

A cospan of a typed 3-diagram has a list of merge cones in each leg. The singular height of the
`q`-th cone is its index less `n - 1` for each earlier cone with `n` source heights (`tgtHt`).
Cones of the two legs at the same singular height form a *segment*. A cone with no partner is a
pure contraction, and the other leg keeps its merged height: its partner is its *keep*
(`MergeG.keep`), one source height carrying the cone's items as passive events at their offsets.

* `pairCones F B dF dB` pairs the legs, bottom to top; `dF`, `dB` accumulate `Σ (n - 1)` as
  integers (a cone with no source height adds a height to the singular slice). The
  position of a forward keep in the slice below is its singular height plus `dF`. It is
  structural (`pairGo` recurses on the backward leg, `pairCones` on the forward leg), so
  `decide +kernel` evaluates it.
* `MStep ⟨F, B⟩`: a cospan step, its legs as lists of merge cones; the pairing is computed, not
  stored, so a reader only has to read each cone. `MStep.segs` lists the segments top to
  bottom. Processing from the top down keeps each forward cone's index equal to its position:
  the heights below it have not moved. `MStep.OK`: every segment is `MCospOK` on the heights
  current at its turn (`SegsOK`, decidable). `MStep.code`: the codes of the cones.
* `Gens3.segsVal`, `Gens3.mstepVal`: the value, the composite of the segments' `mergeVal`s. A
  keep segment has no 3-cells, so its value is the sort of the cone, then the inverse of the
  trivial sort of the keep.

*Tests* (`Tests/Internal/EvalMergeSeg.lean`). θ beside a bead as a step. The Eckmann–Hilton
contraction (a forward cone and a backward keep) and the expansion of the half braid (the
mirror case), with codes `contract true`/`contract false` and the expected heights. Four beads:
two forward cones, one paired with a backward expansion, the other kept at position 1 above.

## 8q. Cospan steps as the steps of a 3-diagram, and the reader

`Eval/ReadMerge.lean`, `Eval/Resolve3H.lean`.

*The reader* (`readMergeG b k`). The items of a merge cone are read off the target of its code:
each item's generator is at its offset in `W₀` (`readHeight_splice`, under `Tagged`, `Tagged3`
and the new check `Tagged3Bwd`, that the backward cone of each atomic 3-cone reads as its
generator). The kind of an item is its generator's dimension (`atom3_none_of_atom2`). The source
heights of the items are not at a fixed place in the code: whether an event at a block boundary
belongs to the block on its left or right shows only in the singular witnesses (two scalars `α`
at one offset on heights 0 and 1, merged in either order, differ only in the index of a cone of
`sing[0]`). So the reader *searches*: every passive event gets a height below `n`, every 3-cell
an increasing list of heights (`sublistsLen`), and the first candidate whose code is `k` and
which is disjoint is returned. `readMergeG_sound`: the result has code `k` and is disjoint.
`readMergeG_isSome`: the code of any disjoint merge cone has a reading.

*Canonical cones* (`MStep.Read`, decidable). A step's cones must be the readings of their own
codes. This makes the reading of a step from its code exact (`decodeStep_code`) with no
hypothesis at all, so resolution is complete without tagging, and a checked 3-cell has at most
one resolution on a presentation tagged in dimension 2 (`Resolution3H.ext_tagged`, which needs
`Tagged` only for the heights of the source). It is no restriction for the resolution theorem:
a classified cone is the code of some disjoint merge cone, so it has a reading, which is again a
disjoint merge cone with that code. The facts the theorem derives hold for every such cone.

*Steps* (`Eval/Resolve3H.lean`). Steps are `MStep`s: `Step3OK` is `MStep.OK` and `MStep.Read`;
the value of a step is `Gens3.mstepVal`. A 3-generator in context is the step of one 3-cell cone
in each leg; a contraction is a forward cone with a backward keep.

*Tests* (`Tests/Internal/EvalResolve3H.lean`). The EH contraction and half braid, a generator
next to a contraction, and the associator resolve as expected, by `decide +kernel`.

## 8r. The resolution theorem in dimension 3, from the one-cospan lemma

`Eval/ResolveTyped3.lean`.

`ConeClassified P d` (K2's `cone3_classify`, #260, conditional on `PassiveCov` and `MergeCover`)
says every cone of every cospan is a disjoint merge cone. With the reader (§8q) every cospan is
then read as a step whose cones are canonical (`decodeStep_of_classified`, under `Tagged`,
`Tagged3`, `Tagged3Bwd`).

`StepsLand` is the one-cospan lemma, the analogue of `height_of_typed`. From heights typed on the
source word that code the regular slice below cospan `j`, the step read off it is typed
(`MStep.OK`), and its next heights code the regular slice above. `resolve3H_of_land` chains it
from the top, as `hchain_of_typed` does. `Cell.resolve3H?_isSome_of_typed` is the resolution
theorem. Its hypotheses are `ConeClassified`, the resolution of the source 2-diagram
(`wEnd`, `resolveH`; the 2-dimensional theorem gives these for typed, unit-free sources), and
`StepsLand`.

**`StepsLand`** is reduced to `StepFacts` in §8v, and proved for checked classified 3-cells in §8z. For each segment of a classified cospan it derives `MCospOK`:
* the slice bookkeeping: cone sources are the slice cospans at their index (checker, as
  `succ_fwd_source`), the keep sides carry the merged heights (cone target equals the slice above
  at the keep's position), the heights after all segments code the slice above, and both slices
  are typed with the same final word (the 2-dimensional theorem on the slices, globularity);
* `Sorts` of both cones: **done** for every disjoint merge cone (§8s);
* `cells`: **reduced** to `MergeG.Window` (§8u): each 3-cell's block of `W₀` is `d.w`, starting at
  `d.a`. What is left is that the checker gives `Window` (the apex cone of the target, matched with
  the letters of `W₀` by `checkCone`, with a presentation check that the apex cone of each atomic
  3-cone has source `d.w` and starts at `d.a`);
* `apply`: **done** for a cone pair with equal targets and for a pure contraction with its keep
  (§8t); what is left is that the segments of `pairCones` are such pairs (the bookkeeping).

## 8s. The sort of a disjoint merge cone

`Eval/MergeSort.lean`.

`MergeG.sorts_of_disjoint`: every disjoint merge cone sorts (`MergeG.Sorts`). The insertion
sort runs from the end of the flat source order. A *state* gives each piece its stage, the number
of its local events already applied, and `canonK σ` is the canonical order from the state `σ`:
the pieces right to left, each with its remaining local events, at their offsets in the word
where the pieces to its left are at their stages.

* The sort of the empty suffix is `canonK` at the top, where no event remains (`canonK_top`).
* Inserting the next event of piece `q` into `canonK σ'`, where `σ'` is `σ` with `q` one stage
  further, gives `canonK σ`, and the insertion is valid (`insK_canonK`). The event moves past the
  events of the pieces to its right, whose offsets lose the change of length of the event; each
  of them lies right of the event's target block, because the blocks are disjoint and left to
  right and the local event lies in its local word (`MPiece.LocOK`, from the typing of the
  declared boundary, `Bd3.ok`).
* A height inserts its events left to right (`sort_height`). A piece whose local height `m` is at
  height `k` inserts that local height's events one by one (`insert_chunk`): its event stage
  goes from `est (k + 1)` down to `est k`, where `est k = evc (stage k)` counts the events of its
  local heights below `k` (`MPiece.est_succ`, the heights being strictly increasing). The states
  between are `chSt`.
* At the bottom every stage is zero, and `canonK` is `canon` (`canonK_zero`).

## 8t. Cone-level parts of the one-cospan lemma

`Eval/StepsLand.lean`.

* `items_strip_of_target`: two merge cones whose codes have the same target have the same items
  up to source heights. The target reads as the generators of the items at their offsets
  (`readHeight_splice`), and the kind of an item is the dimension of its generator
  (`atom3_none_of_atom2`). With `seq3Apply_partner` this gives `apply_of_target`: the 3-cells of
  the forward cone end at the canonical order of the backward one.
* `apply_keepB`, `apply_keepF`: the same for a pure contraction and its keep, in either leg.
* `readMergeG_back`, `readMergeG_index`: a reading is in its leg, at the index of its cone, with
  one source height per source cospan.
* `keep_pieces`, `keep_sorts`, `keep_src`: the keep of a pure contraction has local cones with the
  same blocks, and its sort is valid (`MergeG.sorts_of_pieces`, which does not need the cover
  condition of `Disjoint`).

## 8u. The 3-cells of a merge cone are typed on its canonical order

`Eval/MergeCells.lean`.

`MergeG.cells_of_window`: for a forward disjoint merge cone whose canonical order is typed on
`W`, the 3-cells are typed on it (`seq3OK`), if each 3-cell's block of `W` is the source word
of its generator, starting at its start point (`MergeG.Window`, with the block inside `W`). The
3-cells are applied right to left. The events before each one belong to items on its right, at
offsets past its block (`canonAux_off`, `pairwise_blk`), so they do not change the word up to the
end of the block (`take_seqApply`). The end point after the block comes from the typing of the
word and of the declared source (`Bd3.ok`). Each application keeps the list typed
(`ev3At.apply_ok`).

## 8v. The resolution theorem in dimension 3, from the checker-level facts

`Eval/Resolve3Main.lean`.

`StepsLand` is derived (`stepsLand_of_facts`) from `StepFacts`. For every cospan read from
heights coding the regular slice below it, each segment has its `SegFacts`, and the heights
after the step code the regular slice above. `SegFacts` is the checker-level part of `MCospOK`:

* `len`, `src`: the forward cone's source heights are the heights at its index;
* `pair` (`PairKind`): the segment is two disjoint readings with equal targets, or a disjoint pure
  contraction with its keep in the other leg;
* `window` (`MergeG.Window`): each 3-cell's block of the word below the cone is the source word of
  its generator.

The other conditions are proved (`mCospOK_of_facts`): the legs and `src'` from the kind of the
segment; both sorts (`MergeG.sorts_of_disjoint`, `keep_sorts`); `cells` (`MergeG.cells_of_window`,
with `canon` typed by `sortK_ok`, the typing of the sort without a model; a forward keep has no
3-cells); `apply` (`apply_of_target`, `apply_keepB`, `apply_keepF`); and `next`, `tgt`
(`next_of_cells`): the sort of the backward cone undone (`sortK_rev`, each insertion undone by
the interchange of a left event moved first, `swapE_rev`) types its flat source order on the
word below the cone, with the final word of its canonical order, which the 3-cells and the sort
of the forward cone carry back to the source heights of the forward cone.

`Cell.resolve3H?_isSome_of_facts` and `eval3_wellDefined` state the resolution theorem from
`StepFacts`; §8z discharges it.

## 8w. The source heights of a merge cone as a splice

`Eval/HeightSplice.lean`.

`MergeG.heightCode_heightAt`: for a disjoint merge cone, the code of source height `k`
(`heightAt`) is the splice of the pieces' local height codes (`MPiece.locCode`: the code of the
piece's local height at `k`, in local coordinates, or the identity). The forward leg is spliced
with the local lengths below the height (`regLen (stage k)`), and the backward leg with those
above it (`regLen (stage (k + 1))`). A local height shifted to its place has the local code
shifted (`heightAux_shift`); this needs its events left to right and disjoint (`HSorted`, which
`bd3Ev?` checks, `Bd3.srt`). The offsets agree because the change of length of each local height
is that of its declared boundary (`MPiece.eLen_chunk`). This is the source side of the code of
a merge cone as a splice, which K2's `MergeCover` uses.

## 8x. The windows of the 3-cells, from the checker

`Eval/Window.lean`.

* `slices_heights`: the regular 1-slices of a 2-diagram whose cospans are the codes of heights are
  the words after the heights below them. Splicing the forward cones of the code of a height in
  and its backward cones out applies its events right to left (`AtomBdry`, `AtomCone`). Only the
  slices are used, not their typing.
* `Apex3` (decided by `apex3B`): in the forward leg of the target of the forward cone of the
  atomic cone of each 3-generator there is exactly one cone, the apex, at offset `0`, with the
  source word of the generator as its source and a target starting at its start point. It holds
  for `Bead3` and the internal monoid (`Tests/Internal/EvalResolve3H.lean`).
* `MergeG.window_of_checkCone`: the target of a forward merge cone is the pieces' targets side by
  side, so the apex of each 3-cell is a cone at its offset. The checker splices it into the slice
  below the cone, so its source is the block there, and checks its point against the point of the
  slice there, which is where the prefix of the typed word ends (`wEnd_slice`).

## 8y. The segments of a classified cospan

`Eval/PairBook.lean`.

A cospan `⟨F, B⟩` of a 3-code splices its forward cones into the regular slice below
(`spliceFwd 0 F R = S`) and its backward cones out of the singular slice (`spliceBwd 0 B S = R'`).
`pairCones` walks both legs by singular height, and keeps an invariant (`Inv`):

* the remaining cones of both legs are spliced from the current position `t0` of `S`, at the
  current positions `pR = t0 + dF` of `R` and `pR' = t0 + dB` of `R'`;
* each remaining cone with 3-cells has a partner among the remaining cones of the other leg at its
  singular height (`sht`).

At the start this is the slices (`slicesAux_spec`) and the classification (`cls_of_classified`:
the singular heights `sht` are `tgtHt`, and merge cones with the same code have the same 3-cells,
`gens_eq_of_cone`). Each branch of `pairCones` peels one segment off both splices:

* `step_pair`: two cones at the same singular height have the same target, the cospan of `S`
  there;
* `step_fwd`, `step_bwd`: a cone with no partner at its singular height is a pure contraction,
  since the partners of the other leg's cones are elsewhere, and its keep has one source height
  coded by the cone's target (`keep_code`), which is the cospan of the other regular slice there.

`book_pairCones` collects what this gives (`Book`): the forward blocks are in order; each is the
source of its cone (`heightsCode_inj`); each segment is a cone pair or a pure contraction with its
keep (`PairKind`); each forward cone is a reading or a keep; and the heights built from the
bottom (`build`) code `R'`. The segments are processed from the top down, which leaves each
forward block where it was (`segsNext_prefix`, `segsNext_build`), so `SegsFacts` holds
(`segsFacts_of_blocks`). `stepFacts_of_windows`: every step of a classified 3-code has its
`StepFacts`, given the windows of its forward readings (`StepWindows`).

## 8z. The resolution theorem in dimension 3

`Eval/Resolve3Checked.lean`.

`stepWindows_of_checked`: the windows of the forward readings of every step of a checked 3-code
hold, by `MergeG.window_of_checkCone` on each forward cone (`checkR_cones` of the slice check).

**The main theorem in dimension 3.** Take a presentation with the decidable checks `Tagged`,
`Tagged3`, `Tagged3Bwd`, `AtomBdry`, `AtomCone` and `Apex3`, and a checked 3-cell
`c : Cell P 3 s t` with:

* `ConeClassified P c.code`, K2's `cone3_classify`;
* the resolution of its source (`hb`, `hE`), which the 2-dimensional theorem gives for typed,
  unit-free sources.

Then `c` resolves (`Cell.resolve3H?_isSome_of_classified`). It has exactly one resolution, and in
every Gray model its value `evalCell3H G r` is the same for every resolution
(`eval3_wellDefined_of_classified`).

## 8za. The source of a typed 3-cell resolves

`Eval/Resolve3Typed.lean`.

`source_resolves`: the source of a checked, locally typed 3-code with no weak unit in its slices
(`UF3`) resolves into heights. It is checked (`check_src`) and typed (`localTyped_src`), and it is
the first slice of the code, so `UF3` says that its 1-dimensional slices have no weak unit; the
2-dimensional theorem (`hchain_of_typed`, `resolveH_of_chain`) gives `hb` and `hE`.

So the resolution theorem in dimension 3 needs only the classification, typing and decidable
checks on the presentation: `Resolvable` (§8), `Tagged`, `Tagged3`, `Tagged3Bwd` and `Apex3`
(`Cell.resolve3H?_isSome_of_typed3`, `eval3_wellDefined_of_typed3`). With K2's `cone3_classify`,
the classification reduces to `MergeCover` and `hB3` (`Cell.resolve3H?_isSome_of_mergeCover`).

## 8zb. Codes of typed event lists and trees pass the checker

`Eval/TreeCheck.lean`.

* `atom2_check`: the atomic cone of a 2-generator, on its declared source, is checked (from its
  compilation, `compileCell_inv`, `check_ext`).
* `ev_check`: the code of an event typed on a checked word is the atomic cone whiskered by the words
  on its two sides (`check_whiskerRight0_one`, `check_whiskerLeft0_one`), so it checks. Its target
  is the word after the event (`slices_heights`).
* `seq_check`: the code of a typed event list checks, with the word after the events as target
  (`Diag.comp_ok`). `FTree.OK.check`: so does the code of a typed formation tree.

The word is a checked 1-diagram whose source point is positive and has the id of the start point.
Points are read through their ids, so two decidable checks on the presentation are needed:
generators with the same id are equal (`GenIdsUnique`, `genIdsUniqueB`), and the declared source
of every 2-generator starts at a positive point (`SrcPos`, `srcPosB`). With `AtomBdry` and
`AtomCone`, these are the hypotheses.

Whiskering along the 0-boundary keeps codes checked in every dimension (`whiskerRight0_check`,
`whiskerLeft0_check`, from K2's `whiskChecks` at `m = 0`). So K2's `localTyped_whiskerRight0`
and `localTyped_whiskerLeft0` hold with no hypothesis on the check of the whiskered code
(`localTyped_whiskerRight0'`, `localTyped_whiskerLeft0'`).

## 8zc. The obligations of 3-dimensional declarations

`Eval/Model.lean` (`eq3`), `Eval/Model3.lean` (`rel3`), `Eval/Sides.lean`.

`eq3` and `rel3` quantify over the resolutions of the two sides of a declaration into heights.
An earlier form quantified over event lists with one event per height (`seqCode`). That form
imposed nothing on a declaration with a side that holds a height of several events: no event
list has its code. For example (`Tests/Internal/EvalSides.lean`), let `α : a ⇒ a` and declare
`R : α ⊗ α = id`, where `α ⊗ α` is one height holding both beads, as contraction produces. No
event list codes it (`no_events`), so every interpretation of `α` satisfied the old obligation.
Now every model makes the height `[α, α]` the identity (`R_holds`).

A declaration whose sides do not resolve into heights still imposes nothing. `SidesResolve P`
(decided by `sidesResolveB`) says that the sides of every 3-dimensional declaration resolve, on
the source word of the source, with the same final word (`SidesRes`). Under it, each
declaration's obligation is an equation (`Model2.eq3_of_sides`, `Model2.eq3_nonvacuous`,
`Model3.rel3_of_sides`).

3-generators are read into heights (`bd3Ev?`, by `resolveH`). A boundary height may hold
several events; the generator's value in a `Gens3` is a 3-cell between the values of the heights
flattened (`Bd3.es = flat Bd3.hs`, each height right to left), as for the sides of `eq3`. For
example (`Tests/Internal/EvalLocal3.lean`), `θ : α ⊗ α ⇛ id` has a value, and `Model2.toModel3`
makes it the obligation that the height is the identity. K2's `hB3` (`Bd3Read`, `bd3ReadB`) now
says that every boundary reads into heights, and the merge cones hold such generators as pieces
with local heights (§8n, §8zd).

## 8zd. The resolution theorem in dimension 3, final form

`Eval/Resolve3Final.lean`.

**A checked, locally typed 3-cell with no weak unit in its slices (`UF3`) resolves, and has one
value in every Gray model** (`Cell.resolve3H?_isSome_final`, `eval3_wellDefined_final`). The
classification of its cones is K2's `cone3_classify_typed`. The resolution of its source is
`source_resolves` (§8za). The hypotheses on the presentation are decidable checks: lawful labels,
normal and unit-free atomic cones (`LabelLawful`, `ConesNormal`, `ConesUF`), typed declared
boundaries matching the atomic cones (`BdTyped`, `AtomBdry`, `AtomCone`, `Atom1Letter`), readable
3-generator boundaries (`hB3`, read into heights, a height holding any number of events), tags (`Tagged`, `Tagged3`, `Tagged3Bwd`) and apexes (`Apex3`).

The local slices of a 3-cell piece (`cell_local`, `Eval/PieceLocal.lean`) come from its declared
boundary read into heights. The code of a height contracts the source block of each event to one
letter in its forward leg and expands it to the target block in its backward leg
(`heightAux_len`), so the slices of the code of a list of heights change length by the heights'
events (`slices_heights`): the singular slice `m` has length `regLen m + |h| - Σ src`, and the
regular slice `m + 1` follows by `MPiece.regLen_height` (from `eLen_chunk`). An earlier form
assumed one event per boundary height (`Bd3Single`) and read the slices from event lists
(`slices_seq`).

## 8ze. The obligations of 4-dimensional declarations

`Eval/Model3H.lean`, `Eval/Sides.lean`.

`Model3.eq4` quantifies over the resolutions of the two sides of a 4-dimensional declaration
`S ⇛ T` into steps. These are generator steps and merge cospans (`MStep`, `Steps3OK`,
`steps3Code`), from the same heights of the source of `S`, valued by `Gens3.evalSteps`, as for
`evalCell3H`. An earlier form quantified over lists of 3-generator events (`seq3Code`). Like the
earlier `eq3`, it imposed nothing on a declaration whose sides have interchanger steps or
heights of several events. `Model3` moved from `Eval/Model3.lean` to `Eval/Model3H.lean`, after
the steps. `SidesResolve4` (decided by `sidesResolve4B`) says that the sides of every
4-dimensional declaration resolve. Under it each obligation is an equation
(`Model3.eq4_of_sides`, `Model3.eq4_nonvacuous`).

## 8zf. Gray-enriched sesquicategories

`Eval/GraySesqui.lean`.

The target in dimension 4. In a Gray category the 3-cells of a hom `a ⟶ b` form a strict
2-category, so two 3-cells composed along a 1-cell interchange strictly. In dimension 4 they
interchange up to an invertible 4-cell (the interchanger of two 3-events), so each hom `a ⟶ b`
must itself be a Gray category: 1-cells of `B` as objects, 2-cells as 1-cells, 3-cells as
2-cells and 4-cells as 3-cells. `GraySesqui B` is this: a category `B`, a Gray category on each
hom (`homCat`, `homGray`), and whiskering by 1-cells on 2-, 3- and 4-cells (`⊴ ⊵`, `⊴₃ ⊵₃`,
`⊴₄ ⊵₄`), a strict functor of Gray categories, strictly associative and unital in the 1-cell.

A structure over a `GrayCategory` cannot carry these 4-cells: its homs are strict Mathlib
bicategories, where whiskering exchange holds on the nose. So `GraySesqui` is a separate class,
and every Gray category is one, with 4-cells the equalities of 3-cells (`StrictGray4`).

**Support boundary.** `GraySesqui` has no interchanger of two 2-cells along a 0-cell (a 3-cell,
natural up to 4-cells). The values of 3-diagrams with interchanger steps or merge cospans need
it; it is the extra structure `GraySesquiI` (§8zk). The 3-slices of the 4-diagrams evaluated
here are lists of 3-generator events.

## 8zg. 2-diagrams and 3-events in a Gray-enriched sesquicategory

`Eval/SesquiEval.lean`.

`Gens2S` and `Gens3S` are `Gens2G` and `Gens3` with values in a `GraySesqui`. The values of
events, event lists, 2- and 3-cells in context and 3-events (`evalEv`, `evalSeq`, `evalSeqTo`,
`ctx`, `ctx₃`, `evalEv3`, `evalSeq3`) are defined as in `Eval/GrayEval.lean` and
`Eval/Model3.lean`, one level up: 3-cells are whiskered by 1-cells (`⊴₃`, `⊵₃`) and by 2-cells
in the hom Gray categories (`⊲`, `⊳`). The composition and whiskering coherence laws of event
lists (`evalSeq_append`, `evalSeq_whisker`) and `evalSeqTo_ctx` hold with the same proofs. A
Gray model is a model in `StrictGray4` with the same values of event lists
(`Gens2G.evalSeq_toSesqui`, `Gens3.toSesqui`).

## 8zh. Whiskering coherence for 3-events

`Eval/Ev3Whisker.lean`.

A list of 3-events on `E₀` (on the word `s`), shifted into `Epre ++ shift E₀ ++ Epost` (on
`U s V`, `Ev3.shift`), stays typed and acts inside its block (`seq3_whisker`). Its value is the
value of the list on `E₀` in context, `ctx₃` (`Gens3S.evalSeq3_whisker`; one 3-event:
`Gens3S.evalEv3_whisker`). This is the 3-event form of `evalSeq_whisker`, and it gives the
source of a 4-event: the shifted source of its 4-generator, in context.

The proof is `cx_comp`: a 3-cell in context, in context again, is the 3-cell in the composite
context, up to `eqToHom`. Both sides are normalised by the strict laws of whiskering by 1-cells
(it is a strict Gray functor) and of the hom Gray categories. `simp` does not rewrite the
`eqToHom` 2-cells by which 3-cells are whiskered (they are dependent arguments), so whiskerings
are first merged (`gray_whiskerLeft_whiskerLeft`) and the two sides compared by a congruence
lemma (`gray_whisk_cancel`).

## 8zi. 4-events and models in dimension 4

`Eval/Model4.lean`.

The 4-diagrams evaluated here have 3-slices that are lists of 3-generator events, as §8i first
evaluated 3-diagrams whose 2-slices are event lists. The declared boundary of a 4-generator
(`Bd4`, read by `bd4Ev?`) is the heights of the source 2-diagram of its source and its two
sides as typed lists of 3-events on their events, with a common end (`tgt`). A 4-event
`(p, j, k, i)` replaces the 3-events of the source side of `i`, shifted by `j` events and `k`
letters, from position `p` of a list of 3-events, by those of the target side (`ev4Apply`). The
event list at position `p` must have the source events of `i` at `(j, k)`: `ev4At` says this by
`ev3At` for the source 2-diagram of `i`, read as the boundary of an identity 3-generator
(`Bd4.blk`). Its code is the atomic cone of `i` shifted by `[p, j, k]` (`ev4Code`).

`Gens4` gives each 4-generator a 4-cell from the value of its source side to the value of its
target side (transported to a common end). The value of a 4-event (`Gens3S.evalEv4At`) is the
generator in context (`cx₄`, whiskered by the values of the words and events around its block),
whiskered in the hom Gray category by the values of the 3-events before and after it. Its source
and target are the values of the two lists of 3-events by the composition law for lists of
3-events (`evalSeq3_append`) and the whiskering coherence law (`evalSeq3_whisker`, §8zh)
(`ev4_src`, `ev4_tgt`). `Gens4.evalSeq4` composes the values of a list of 4-events.

`Model4` asks for the relations of dimensions 1–4 as equations (4-relations on the resolutions
of their sides into 3-events) and for every 5-dimensional declaration as an equation between
the values of the resolutions of its sides into 4-events (`eq5`, through `seq4Code`, as the
first form of `Model3.eq4`). 4-diagrams are read as 4-events in §8zj.

## 8zj. Reading 4-diagrams as 4-events

`Eval/Resolve4.lean`.

As §8j one dimension up. `readEv4` reads a cospan of a 4-diagram: its single forward cone gives
the 3-event position `p`, and `readEv3` of the cone's target gives `(j, k, i)`. `decodeEv4`
keeps the result only if its code (`ev4Code`) is the cospan. Under `Tagged4` (decided by
`tagged4B`: every atomic 4-cone reads as its own generator at `(0, 0, 0)`) the code determines
the 4-events (`seq4Code_inj`). `resolve4` decodes the cospans one by one from a list of 3-events
on an event list, checking each 4-event (`ev4OK`); it is sound (`resolve4_sound`) and, in the
tagged case, complete (`resolve4_complete`).

A `Resolution4` of a checked 4-cell `S ⇛ T` is the heights of the source 2-diagram of `S`, the
3-events of `S` and typed 4-events forming the code of the cell, ending at the 3-events of `T`.
`Cell.resolve4?` finds one with `resolveH`, `resolve3` and `resolve4`. On a presentation tagged
in dimensions 2, 3 and 4 a checked 4-cell has at most one resolution
(`Resolution4.ext_tagged`), and `resolve4?` finds every one (`Cell.resolve4?_eq`). Its value in
a `Gens4` (`evalCell4`, the value of the list of 4-events) therefore depends only on the code
(`evalCell4_unique`).

This is the resolution theorem in dimension 4 for the 4-diagrams of §8zi: those whose 3-slices
are lists of 3-generator events, each read as a 3-event with one forward cone.

## 8zk. The interchanger of 2-cells along a 0-cell

`Eval/GraySesquiI.lean`, `Eval/IchgS.lean`.

`GraySesquiI B` is extra structure on a `GraySesqui B`: the interchanger
`ι α β : α ⊵ g ≫ f' ⊴ β ≅ f ⊴ β ≫ α ⊵ g'` of two 2-cells along a 0-cell, an invertible 3-cell
(an isomorphism in the hom Gray category of `a ⟶ c`), and its naturality in 3-cells as
invertible 4-cells (`ιL`, `ιR`), in place of the naturality equations of a Gray category. The
laws that hold strictly are those of a Gray interchanger, as equations of 3-cells: the
interchanger of a composite in each variable (`ι_comp_left`, `ι_comp_right`) and of whiskered
2-cells (`wl₃_ι`, `ι_wr_left`, `wr₃_ι`). A Gray category is a `GraySesquiI` (`StrictGray4`): `ι`
is its interchanger, and `ιL`, `ιR` are its naturality equations.

The values of §8k carry over (`Eval/IchgS.lean`): on a word cut as `U s₁ M s₂ V` (`Five`), the
two orders of two disjoint events have the values `(α ⊵ S₂ ≫ f' ⊴ θ) ⊵ V` and
`(f ⊴ θ ≫ α ⊵ T₂) ⊵ V` up to reassociation (`Gens2S.pair₁`, `Gens2S.pair₂`), the source and
target of `ι α θ` whiskered by `V`. `Gens2S.ichg` is the invertible 3-cell between them, and
`Gens2S.ichgIn` the same with event lists before and after.

**Support boundary.** The coherence axioms of `ιL` and `ιR` (on composites and identities of
3-cells, on 4-cells, and with whiskering and the interchanger of 3-cells) are not stated; the
values of 3-diagrams use only `ι` (§8zm), and the 4-cells of the block interchanger use `ιR`
(§8zv).

## 8zl. A model in dimension 4 with non-trivial 4-cells

`Eval/Shift4.lean`.

`Shift4.Obj4` is a `GraySesqui` with `GraySesquiI` that has one cell in each dimension below 4,
and the translations of `ℕ` (`Shift`) as 4-cells. Whiskering and every interchanger are
identities. Each axiom holds by `rfl`, since composition of translations is composition of
functions, except the interchange law of 4-cells in the hom 2-categories, which is
commutativity of translations. `Shift4.gens4 P v` interprets the 4-generator `i` as the
translation by `v i`. The value of a list of 4-events is then the translation by the sum of the
values of their generators (`Shift4.evalSeq4_apply`), and so is the value of a resolved checked
4-cell (`Shift4.evalCell4_apply`). For a presentation with no 5-dimensional declarations
(`No5`, decided by `no5B`) every `v` gives a `Model4` (`Shift4.model4`).
`Tests/Internal/EvalShift4.lean` evaluates the checked 4-cell `inv : assoc ; assoc' ⇛ id` to
the translation by `7` with `inv ↦ 7`, and shows that `inv ↦ 7` and `inv ↦ 3` give it different
values.

## 8zm. Contractions and merge cospans in a Gray-enriched sesquicategory

`Eval/GSortS.lean`, `Eval/MergeValS.lean`.

The values of §8k, §8o and §8p in a `GraySesquiI`. The merge cones, their typing (`MCospOK`,
`MStep.OK`, `Steps3OK`) and the reading of 3-diagrams as cospan steps (§8q) do not depend on the
target, so only the values are ported. A reordering (`Gens2S.GSteps`) is an invertible 3-cell
between the values of two event lists; a swap of two consecutive disjoint events is the
interchanger `ι` in context (`Gens2S.ichgIn`), and reorderings after or before a list of events
are whiskered by its value in the hom Gray category (`grayWLIso`, `grayWRIso`). The keyed sort of
§8o is a reordering under `SortOK` (`Gens2S.sortSteps`), and the value of a contraction is the
interchanger in context or an identity (`Gens2S.ctrIso`).

A 3-cell in an event context (`Gens2S.inCtx`) is whiskered by the values of the events before
and after it in the hom Gray category. The value of a merge cospan (`Gens3S.mergeVal`) is the sort
of the forward cone, its 3-cells (`Gens3S.evalSeq3`) and the inverse of the sort of the backward
cone, in context; a cospan step (`Gens3S.mstepVal`) composes its segments from the top down; a
list of steps (`Gens3S.evalSteps`) composes its steps. A checked 3-cell resolved into steps
(`Resolution3H`, §8q) has the value `Gens3S.evalCell3H`, which depends only on the cell on a
presentation tagged in dimension 2 (`Gens3S.evalCell3H_unique`).

`Tests/Internal/EvalMergeS.lean` evaluates the contractions of `EH`, the merge cospan of θ beside
a bead and the half braid in an arbitrary `GraySesquiI`, and the interchange contraction and the
half braid in `StrictGray4` of a Gray category and in `Shift4`.

**Support boundary.** These are values of 3-diagrams. The 4-diagrams read in §8zj have 3-slices
that are lists of 3-generator events; 4-diagrams whose 3-slices have contraction or merge steps
are not read, and 4-generators with such sides have no declared boundary (`bd4Ev?` reads the
sides with `resolve3`).

## 8zn. The interchanger of two 3-events

`Eval/GrayCohS.lean`.

In a Gray category two 3-cells on disjoint stretches of an event list commute, because the hom
2-categories are strict (§8m). In a Gray-enriched sesquicategory the homs are Gray categories,
and the two orders differ by an invertible 4-cell: the interchanger of the hom Gray category.

The value of a 3-event is the value of the same 3-event on its own stretch of events
(`ev3At.stretch`), in the context of the events before and after it (`Gens2S.evalEv3At_inCtx`).
For a 3-event `e₁` and a 3-event `e₂` after it whose stretch lies right of the target stretch of
`e₁` (`e₁.1 + d₁.es'.length ≤ e₂.1`), `e₂` applies first at the shifted position `pairE₂' d₁ e₂`
(`pair_ok₂`), then `e₁` (`pair_ok₁`), and both orders end at the same event list (`pair_end`).
Two 3-cells in an event context with the events `C` between them interchange by the
interchanger of `θ₁ ⊳ C` and `θ₂`, whiskered by the events before and after
(`grayFarIso`, `Gens2S.farIchg`); the interchanger of two 3-events (`Gens2S.ichgEv3`) is this
4-cell between the values of the two orders. It needs only `GraySesqui`.

`Tests/Internal/EvalGrayCohS.lean` types θ on both beads of `beads` in both orders and builds the
interchanger of their values in an arbitrary `GraySesqui` and in `Shift4`.

**Support boundary.** This is the value of the interchanger. The 4-diagrams read in §8zj have
4-events only; 4-diagrams with interchanger cospans between 4-events are not read, and the
interchanger has no code.

## 8zo. Cospan steps shifted, and the interchanger whiskered

`Eval/StepShift.lean`, `Eval/IchgWhisk.lean`.

A 4-generator applied in context sits in a 3-slice whose regular slices contain its source
2-diagram at `j` heights and `k` letters. Its source steps appear there shifted: every cone index
by `j`, every item offset by `k` (`MergeG.shift`, `MStep.shift`), and the heights by `k`
(`shiftH`). The source heights of a cone are offsets truncated at zero (`heightAt`); when every
piece of a cone starts right of the pieces before it (`MergeG.OffsOK`, decidable, independent of
the shift) there is no truncation, and the source heights and keyed source orders of the shifted
cone are the shifted ones (`MergeG.src_shift`, `MergeG.srcK_shift`). The canonical orders, the
3-cells and the keep partners shift with no hypothesis (`MergeG.canon_shift`,
`MergeG.cells_shift`, `MergeG.keep_shift`), and the keyed insertion sort commutes with the shift
(`sortK_shift`, `SortOK_shift`, `MergeG.Sorts.shift`).

The segments of a shifted step are not the shifted segments in general: the keep partner of an
unpaired forward cone is built at index `0`, and the forward keep of an unpaired backward cone at
an integer index truncated at zero (`pairGo`, `pairBwd`). The index of a backward cone is not
used by its cospan (`MCospOK`), so only the second truncation matters.

The interchanger whiskered on the left by a 1-cell is the interchanger of the whiskered 2-cell
(`wl₃_ι`, solved as `ι_wl`); transported 2-cells have transported interchangers (`ι_conj`). The
interchanger in context, whiskered by `U'` and `V'`, is the same 3-cell in the composite context
up to transports (`ichgIn_whiskAbs`). On event lists, the interchanger of two disjoint events of
a word `w`, with events `rest` after them, in the context of `U'` and `V'`, is the interchanger of
the shifted events on `U' w V'` (`Gens2S.ichgIn_whisk`); the cut of the larger word is the
whiskered cut (`Five.whisk`).

`Tests/Internal/EvalStepShift.lean` shifts a cone of the two-cone step on four beads by two
heights and three letters.

**Support boundary.** These are the parts of the value of a shifted cospan step in context that
concern one cone and one interchanger; reorderings are §8zp.

## 8zp. Reorderings whiskered

`Eval/GStepsWhisk.lean`.

A reordering `s` of events on `w` and a reordering `sb` on `U' w V'` are related
(`GSteps.Whisk`) when, for the events of `sb` equal to the events of `s` shifted by `|U'|`, the
value of `sb` is the value of `s` in the context of `U'` and `V'` (`ctx₃` with no events around),
up to transports at both ends (`EqConj`). The lists of `sb` are arbitrary and their equality to the
shifted lists is a hypothesis, so that reorderings whose lists agree only up to arithmetic (the
shifted `unshift`, the sort of shifted keys) can be related.

The relation holds for `refl`, `ofEq` and `vac`, is preserved by `trans` and `cons`, and holds
for two swapped events (`GSteps.Whisk.swap`, from `Gens2S.ichgIn_whisk`) and so for `swapK`. A
reordering after events `A` is the reordering in the context of `A` with empty words
(`GSteps.pre_iso`, from `cx_unit_left`); `cons` then follows from `ctx₃_ctx₃` applied twice, the
two composite contexts being the same. By induction the keyed insertion sort and the sort of
shifted keys are related to the sorts of the keys (`Whisk.insSteps`, `Whisk.sortSteps`), and the
sort of a shifted merge cone to the sort of the cone (`Whisk.sortIso`, under `MergeG.OffsOK`).

The final word of `sb` is arbitrary too, equal to `U' F V'` by a hypothesis, so that the relation
applies to reorderings whose final word is computed (as in `Gens3S.mergeMid`). Empty event lists
in the context arguments of `ctx₃` are typed through `Gens2S.nilOK` and `Gens2S.nilApply`, so that
`ctx₃_comp` and `ctx₃_id` rewrite these contexts.

## 8zq. The cone part of a merge cospan whiskered

`Eval/MergeWhisk.lean`.

For a merge cospan `(m, m')` typed on heights `hs` on `w`, and the shifted cospan
`(m.shift J k, m'.shift J' k)` typed on heights `hsb` on `wb` whose word below the cone is
`U' W₁ V'` (`|U'| = k`, `W₁` the word below `m` on `w`), the cone part of the shifted cospan
(`Gens3S.mergeMid`) is the cone part of `(m, m')` in the context of `U'` and `V'`, up to
transports (`Gens3S.mergeMid_whisk`). The two sorts are related by `Whisk.sortIso`, the inverse
sort through `Gens2S.ctx₃Iso` and `EqConj.inv`, and the 3-cells by `evalSeq3_whisker` (the cells
of the shifted cone are the shifted cells, `MergeG.cells_shift`). The hypotheses are `OffsOK` of
both cones (decidable), the word below the cone, and the word after it.

## 8zr. Merge cospans whiskered

`Eval/MergeValWhisk.lean`.

A merge cospan `(m, m')` typed on heights `hs` on `w` is applied in context on heights
`pre ++ shiftH k hs ++ post` (`|pre| = J`) whose word below the block is `U' w V'` (`|U'| = k`),
as the shifted cospan `(m.shift J k, m'.shift J' k)`. The heights after it are the heights after
`(m, m')`, shifted and in the same context (`mNext_shift`), and its value (`Gens3S.mergeVal`) is
the value of `(m, m')` in the context of the events of `pre` and `post` and of the words `U'` and
`V'`, up to transports (`Gens3S.mergeVal_whisk`).

The value of a merge cospan is its cone part (§8zq) in the event context of the heights below and
above the cone (`Gens2S.inCtx`). An event context is `ctx₃` with empty words
(`Gens2S.inCtx_eq_ctx₃`, from `cx_unit`), so the two contexts compose by `ctx₃_ctx₃`, and the
composite event lists agree (`Gens2S.ctx₃_congr`). The hypotheses are `OffsOK` of both cones, the
word below the block and the word after it; the heights of the shifted cospan are any list equal
to `pre ++ shiftH k hs ++ post`.

## 8zs. Segments and cospan steps whiskered

`Eval/SegsWhisk.lean`.

A cospan step `s` shifted by `J` heights and `k` letters (`MStep.shift`) has as segments the
shifted segments of `s` (`MStep.segs_shift`, from `pairCones_shift`), related by `SegRel`: the
forward cone is shifted by `(J, k)`, the backward cone by `k` letters and some number of heights.
This needs one condition on `s`. The index of the forward keep of an unpaired backward cone is an
integer truncated at zero (`pairGo`, `pairBwd`); `keepsB` checks that none is truncated, and does
not depend on the shift (`MStep.KeepOK`). (The index of a backward cone that is the keep partner of
an unpaired forward cone is `0` and is not shifted, but it is not used.) `MStep.ShiftOK` asks for
`KeepOK` and for `MergeG.OffsOK` of both cones of every segment: a decidable check on each step.

Under `ShiftOK`, the heights after shifted segments, steps and lists of steps are the heights
after the unshifted ones, shifted and in the same context (`segsNext_shift`, `MStep.next_shift`,
`steps3Apply_shift`), and their values are the values of the unshifted ones in the context of
`pre`, `post`, `U'` and `V'`, up to transports (`Gens3S.segsVal_whisk`, `Gens3S.mstepVal_whisk`,
`Gens3S.evalSteps_whisk`), by induction from `Gens3S.mergeVal_whisk` and `ctx₃_comp`. As in §8zr,
the shifted lists are any lists equal to the shifted ones.

**Support boundary.** `ShiftOK` is checked on each step, not derived from typing.

## 8zt. 4-events on 3-slices of cospan steps

`Eval/Model4H.lean`.

`Eval.Model4` (§8zi) has 4-events on 3-slices that are lists of 3-generator events. Here the
3-slices are lists of cospan steps, as read by `resolve3H` (§8l): 3-generators, contractions,
merge cospans and interchangers.

The boundary of a 4-generator `i` (`Bd4H`, read by `bd4H?`) is the heights `hs` of the source
2-diagram of its source and its two sides as typed lists of steps `L`, `L'` from `hs` with a
common end, every step of which satisfies `MStep.ShiftOK` (§8zs). A 4-event `(p, j, k, i)` on a
list of steps from heights `H` (`ev4HAt`) asks that the heights after the first `p` steps have the
source heights of `i` at `j` heights and `k` letters (`BlkAt`: they are `pre ++ shiftH k hs ++
post` with `|pre| = j`, and the word below them is `U' w V'` with `|U'| = k`), and that the steps
from position `p` are `L` shifted by `(j, k)`; it replaces them by `L'` shifted likewise
(`ev4HApplyAt`). Its code is `ev4Code`, as with 3-events. The heights at the end of the 3-slice
do not change (`ev4HAt.apply_tgt`, from `steps3Apply_append`).

`Gens4H` extends `Gens3S` with a 4-cell between the values of the two sides of each 4-generator.
The value of a 4-event (`Gens3S.evalEv4HAt`) is that 4-cell in the context of `pre`, `post`, `U'`
and `V'` (`Gens2S.ctx₄`), whiskered by the values of the steps before and after the block, and
transported (`conj₄`) to a 4-cell between the values of the whole lists of steps before and
after: the block is the shifted side in context by `Gens3S.evalSteps_whisk`, and the list is the
composite by `Gens3S.evalSteps_append`. `Gens4H.evalSeq4H` composes the values of a list of
4-events. `Model4H` asks the relations of dimensions 1–4 as equations, 4-relations on every
resolution of their sides into steps, and 5-dimensional declarations as equations between the
values of the resolutions of their sides into 4-events.

**Support boundary.** The heights at the block are exactly the shifted heights of the generator:
no other event shares a height with an event of the block. The list of steps after a 4-event is
checked to be typed (part of `ev4HAt`), not derived: shifted steps are not shown to stay typed.

## 8zu. Reading 4-diagrams whose 3-slices are lists of steps

`Eval/Resolve4H.lean`.

`resolve4H` reads a 4-diagram whose 3-slices are lists of cospan steps as a list of 4-events, one
per cospan, as `resolve4` does (§8zj): each cospan is decoded by `decodeEv4` and the 4-event is
checked with `ev4HOK`. It is sound, and complete on presentations tagged in dimension 4
(`resolve4H_sound`, `resolve4H_complete`). A resolution of a checked 4-cell (`Resolution4H`,
found by `Cell.resolve4H?`) is the heights of the source 2-diagram, typed steps forming the code
of the source 3-diagram (by `resolve3H`), and typed 4-events forming the code of the cell. On a
presentation tagged in dimensions 2 and 4 there is at most one (`Resolution4H.ext_tagged`),
`resolve4H?` finds it (`Cell.resolve4H?_eq`), and the value of the cell in a `Gens4H`
(`evalCell4H`) does not depend on it (`evalCell4H_unique`).

`Tests/Internal/EvalResolve4H.lean` adds to `EH` a 4-generator `c : interchange ⇛ interchange`,
both of whose sides are the contraction step of the scalars `a ; b`. `bd4H?` reads its boundary
(`bd4Ev?`, which needs lists of 3-generator events, does not), `c` as a checked 4-cell resolves
into the single 4-event `(0, 0, 0, c)`, and its cone shifted by one height reads on `a ; a ; b`
as `c` at height offset `1`, but not unshifted. The cell has a value in every `Gens4H`, and in
`Shift4` as a `Gens4H`, independent of the resolution.

**Support boundary.** Interchangers of steps are a separate kind of cospan, read with 4-events
in §8zx. Not done: the coherence of the naturality 4-cells of `GraySesquiI`, a typing argument that
would derive the checks of `ev4HAt` and `MStep.ShiftOK` (the analogue for `Bd4H` of `ev4At.blk`,
§8zi), a model with non-trivial cells below dimension 4, and the resolution theorem for typed
4-cells.

## 8zv. The block interchanger in a Gray-enriched sesquicategory

`Eval/BlkS.lean`.

The block interchanger of §8m (`Eval.GrayCoh`) one dimension up, in a `GraySesquiI`. An event on
the declared source `S` of a 2-generator at offset `|U|` in `U S R`, and events `L` on `R`, go in
either order (`Gens2G.ord1`, `Gens2G.ord2`, whose typing is shared with §8m). Their values are
the source and target of `ι` of the event's 2-cell, whiskered by `U`, with the value of `L`
(`Gens2S.val₁`, `Gens2S.val₂`), and `Gens2S.blk` is that invertible 3-cell. As in a Gray category,
the block interchanger of `L₁ ++ L₂` is that of `L₁`, then that of `L₂` (`Gens2S.blk_append`, an
equation of 3-cells from the strict law `ι_comp_right`).

Naturality in the block is no longer an equation. A 3-cell `Φ` between the values of two blocks
with the same end, lifted past the event's target (`Gens2S.liftL`), then the block interchanger,
against the block interchanger, then `Φ` lifted past the event's source, are related by an
invertible 4-cell, `ιR` of the event's 2-cell and `Φ` with transports (`sesquiBlkNat`,
`Gens2S.blkNat`). With both block interchangers split by `blk_append` it is the braid 4-cell
(`Gens2S.blkBraid`): with `L₁`, `L₂` single events and `Φ` their block interchanger, its two sides
are the two composites of interchangers of three events. In a Gray category (`StrictGray4`) both
4-cells are the equations `Gens2G.blk_nat` and `Gens2G.blk_braid`.

These values use `ι`, `ι_comp_right` and `ιR` only. The coherence axioms of a semistrict
4-category on `ιL` and `ιR` are not stated and not used: their values on identity and composite
3-cells, naturality in 4-cells, compatibility with whiskering by 1- and 2-cells, with
`ι_comp_left`, `ι_comp_right` and the whiskering laws of `ι`, the relation between `ιL` and `ιR`,
and their interaction with the interchanger of 3-cells in the hom Gray categories. They are needed
for equations between composites of these 4-cells, not for the 4-cells themselves.

`Tests/Internal/EvalBlkS.lean` builds, on the scalars of `EH` in an arbitrary `GraySesquiI`, the
block interchanger of `a` with `[b]`, `blk_append` for `[b, b]`, `blkNat` for the identity 3-cell,
and the braid 4-cell of `a` past `[b] ++ [a]` against `[a] ++ [b]`; the braid 4-cell also in
`Shift4`.

## 8zw. Interchangers of steps in 4-diagrams

`Eval/Ichg4.lean`.

A 4-diagram whose 3-slices are lists of cospan steps has, besides 4-events (§8zu), cospans that
interchange two consecutive steps of a 3-slice. The two steps act on disjoint windows of heights:
the lower step `u` on the bottom `u.top` heights `Lo` of the heights before it (`MStep.top`), the
upper step on the rest `Hi`, as a step `v₀` on `Hi` shifted up past the heights below it. In one
order (`ichgOrd₁`) `u` comes first and `v₀` is shifted past the heights after `u`; in the other
(`ichgOrd₂`) `v₀` is shifted past `Lo` and `u` comes second. `Ichg4 = (p, lf)` names the
interchanger of the steps at positions `p` and `p + 1`, the lower one first if `lf`;
`Ichg4.parts` reads `u` and `v₀` off the list of steps (`MStep.lower` shifts a step down), and
`Ichg4.apply` is the list with the other order.

The 4-cospan (`Ichg4.code`) has one cone in each direction at height `p`: the contraction of the
two steps of either order into the step `ichgMerged`, both steps at once, as a contraction of two
events into one height is in dimension 3 (§8k). `MStep.singLen` counts the singular heights of a
step, by which the upper step's cones are shifted in the singular slice.

`decodeIchg4` reads a 4-cospan with a single forward cone as an interchanger at the cone's
height, trying `lf = true` and then `lf = false`, and checks `Ichg4OK` and that the code of the
result is the cospan. It is sound (`decodeIchg4_sound`), and complete up to the order tried: on a
typed interchanger with a code, it reads one at the same position with the same result
(`decodeIchg4_complete`). `Ichg4OK` is decidable and checks the typing of the 3-slice, of `u` on
`Lo` and `v₀` on `Hi`, of both orders, and `MStep.ShiftOK` of both steps, as `ev4HAt` does for
4-events (§8zt).

`Tests/Internal/EvalIchg4.lean` takes the 3-cell of `Bead3` that applies `θ` on two beads, in
either order. Its two 3-slices are read by `resolve3H` as two steps each, related by the
interchanger at `0`; the code of the interchanger in each direction is the contraction that
`contractBase` computes for each 3-diagram, the 4-diagram with that cospan checks, `decodeIchg4`
reads the interchanger in both directions, and `decodeEv4` does not.

**Support boundary.** Steps whose windows overlap (a step through an interchanger) are not
interchangers here. The typing conditions in `Ichg4OK` are checked, not derived. The value of an
interchanger and its use as a step kind are §8zx.

## 8zx. The value of an interchanger, and 4-steps

`Eval/Ichg4Val.lean`, `Eval/Resolve4I.lean`.

The two steps of an interchanger act on disjoint windows `Lo` and `Hi` of the heights before it.
A step on the bottom window is the same step on all the heights, and the upper step shifted past
`Lo` acts on `Hi` (`MStep.next_lo`, `MStep.next_hi`), so both orders end at the same heights
(`ichg_ends`), and the steps after a typed interchanger are typed with the same end
(`Ichg4OK.apply_ok`, `Ichg4OK.apply_tgt`). By the whiskering of steps (§8zs, with no letters on
either side), each step on all the heights has the value of the step on its window in the context
of the other window (`Gens3S.lo_ctx`, `Gens3S.hi_ctx`). So the values of the two orders are, up to
transports, the source and target of the interchanger of the hom Gray category on the values of
the two steps (`Gens3S.winIchg`, which is `Gens2S.farIchg` of §8zn; `Gens3S.ord₁_val`,
`Gens3S.ord₂_val`). The value of a typed interchanger (`Gens3S.evalIchg4`) is that invertible
4-cell, or its inverse if the upper step comes first, whiskered by the values of the steps before
and after it, of the same shape as the value of a 4-event (`Gens4H.evalEv4H`). It uses
`GraySesquiI` only through the values of steps, and not `ιL` or `ιR`.

A 4-step (`Step4`) is a 4-event or an interchanger, with typing, result and code (`Step4.OK`,
`Step4.apply`, `Step4.code`), and lists of them (`seqS4OK`, `seqS4Apply`, `seqS4Code`). The
readings of a cospan (`step4Cands`) are the 4-event read off it and the two interchangers at the
index of its single forward cone; on a presentation tagged in dimension 4 every typed 4-step with
that code is among them (`mem_step4Cands`). A cospan can have more than one typed reading: a
4-event and an interchanger, or an interchanger with either step first. Their values are not
known to agree without coherence axioms on the interchangers that `GraySesquiI` does not state,
so the reader excludes such cospans. A 4-step is unambiguous (`Step4.Unamb`, decidable) if it is
the only typed reading of its code, and `resolve4I` reads a cospan only as an unambiguous 4-step,
so it is deterministic. A typed list of unambiguous 4-steps is the only typed list of 4-steps
with its code (`seqS4_unique`). `resolve4I` is sound (`resolve4I_sound`), and complete on
presentations tagged in dimension 4: it returns every typed list of unambiguous 4-steps that has
the cospans as its code and ends at the target (`resolve4I_complete`). A resolution of a checked
4-cell into 4-steps (`Resolution4I`) consists of unambiguous 4-steps. On a presentation tagged in
dimensions 2 and 4 there is at most one (`Resolution4I.ext_tagged`), `Cell.resolve4I?` finds it
(`Cell.resolve4I?_eq`), and its value in a `Gens4H` (`evalCell4I`, the composite of the values of
its 4-steps, `Gens4H.evalSeqS4`) does not depend on it (`evalCell4I_unique`).

`Tests/Internal/EvalResolve4I.lean` makes the 4-diagram of §8zw a checked 4-cell from `X` to
`X'`, which resolves into `ichg (0, true)`, and the 4-cell that interchanges and interchanges back
a checked 4-cell from `X` to `X`, which resolves into both interchangers, each the only typed
reading of its cospan; both have values in an arbitrary `Gens4H`, independent of the resolution,
and the interchanger has a value in an arbitrary `Gens3S`.

**Support boundary.** A 4-cell with a cospan that has two typed readings has no resolution
into 4-steps here. Steps through an interchanger (overlapping windows), whose value needs the
naturality 4-cells of §8zv, are not 4-steps.

## 8zy. A 3-cell through a contraction

`Eval/ThruVal.lean`.

A 3-diagram can apply a 3-generator `θ` to the event of a height and then contract that height
with the one-event height below it, or contract the two heights first and then apply `θ` to the
same event inside the merged height. The two steps of each order act on overlapping windows, so
a 4-cell between the orders is not an interchanger of steps (§8zw). Its value is the naturality
of the block interchanger in the value of `θ` (`Gens2S.blkNat`, §8zv).

The values of the four steps have closed forms on all the heights. `GConj` relates 3-cells of
the hom Gray category whose 2-cells agree up to transports of their 1-cells, as well as at their
ends; it is preserved by whiskering (`GConj.whisk₂`, `GConj.whiskL`, `GConj.whiskR`).

* **The contraction.** The interchanger in context of two one-event blocks is the block
  interchanger (`Gens2S.ichgIn_blk`), and so is the swap of two consecutive events
  (`Gens2S.swap_blk`). Reorderings with identity values (`GSteps.Triv`) are closed under
  composition and context. The sort of one event, or of two in key order, is trivial, and the
  sort of two events out of key order is their swap (`GSteps.sortSteps_pair_swap`,
  `GSteps.swapK_swap`). So a step of one merge cospan without 3-cells, on all the heights, whose
  forward sort swaps two events and whose backward sort is trivial, has the value of the block
  interchanger (`Gens3S.ctrStep_blk`).
* **The 3-cell step.** A step of one merge cospan with one 3-cell and trivial sorts has the
  value of its 3-event, whiskered by the word before it (`Gens3S.evalEv3_lift`, from §8zh). The
  value is also whiskered by the value of the heights below the cone (`Gens3S.cellStep_pre`), or
  by the value of the events after it in its height (`Gens3S.cellStep_post`).

Write `Φ` for the value of `θ` on the word after the block, ending at its declared event
(`Gens3S.thruΦ`). The 3-cell step then the contraction is, up to transports, the source of
`blkNat` in `Φ` (`Gens3S.thru_src`). The contraction then the 3-cell step is its target
(`Gens3S.thru_tgt`). The value of the 4-cell (`Gens3S.thruVal`) is `blkNat` between them. It is
defined in any `GraySesquiI`. The hypotheses of `thru_src` and `thru_tgt` are decidable facts
about the steps (cones, keyed sources, 3-cells and words); they are checked, not derived.

`Tests/Internal/EvalThru.lean` builds the two orders on `beads` of `Bead3`: `θ` on the second
bead, then the contraction of the two heights; or the contraction, then `θ` on the merged height.
Both 3-diagrams check and read back as their steps. K4's contraction of each order gives the two
cones of a well-formed 4-diagram. Its cospan is not a 4-event, and neither interchanger of steps
at its index is typed. In an arbitrary `GraySesquiI`, `thruVal` is a 4-cell from the value of
the first order to the value of the second.

**Support boundary.** The value covers one shape: two one-event heights making up all the
heights, `θ` on the upper event, and the contraction swapping the two events. There is no
4-step for it. `Step4` has no constructor whose code is the cospan above, so `resolve4I` does
not read that 4-cell.

## 9. Not done (next deliveries)

- **Evaluation in dimension ≥ 4.** 4-dimensional declarations are obligations on models in
  dimension 3 (`Model3.eq4`, §8ze). The target in dimension 4 (`GraySesqui`, §8zf), values of
  2-diagrams and 3-events there (§8zg) and the whiskering coherence of 3-events (§8zh) are
  defined, as are 4-events with their values, `Gens4` and `Model4` (§8zi), and the reading
  and evaluation of checked 4-cells whose 3-slices are lists of 3-generator events (§8zj).
  The interchanger of 2-cells along a 0-cell is the extra structure `GraySesquiI`, and the
  interchanger of two disjoint events has its value there (§8zk), as do contractions, merge
  cospans and 3-cells resolved into cospan steps (§8zm). Two far-apart 3-events interchange by
  an invertible 4-cell (§8zn). Shifted cospan steps, the interchanger, reorderings, the cone part of
  merge cospans, merge cospans, segments and lists of cospan steps commute with whiskering by
  1-cells (§8zo–§8zs). 4-events on 3-slices of cospan steps have values, with `Gens4H` and `Model4H`
  (§8zt), and checked 4-cells whose 3-slices are lists of cospan steps are read and evaluated
  (§8zu). The block interchanger has naturality and braid 4-cells (§8zv). Interchangers of
  steps in 4-diagrams have a code, a reader and a value, and checked 4-cells with 4-events and
  interchangers are read and evaluated (§8zw–§8zx). A 3-cell through a contraction of two
  one-event heights has a value (§8zy). What remains: the
  coherence axioms of its naturality 4-cells, a typing argument deriving
  the per-step checks of §8zs–§8zt and §8zw, 4-cells with cospans that have more than one typed
  reading, steps through an interchanger as 4-steps (a code and reader for the shape of §8zy,
  and the shape with more heights, events or 3-cells), a model with
  non-trivial 4-cells below the top dimension or with 5-dimensional relations (the one of §8zl has
  trivial cells below dimension 4), and the resolution theorem for typed 4-cells (that every
  checked, typed 4-cell resolves).
