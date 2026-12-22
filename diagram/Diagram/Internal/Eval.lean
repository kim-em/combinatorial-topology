module

public import Diagram.Internal.Eval.Model
public import Diagram.Internal.Eval.Eval
public import Diagram.Internal.Eval.Interchange
public import Diagram.Internal.Eval.Order
public import Diagram.Internal.Eval.Height
public import Diagram.Internal.Eval.Schedule
public import Diagram.Internal.Eval.Gray
public import Diagram.Internal.Eval.GrayEval
public import Diagram.Internal.Eval.Model3
public import Diagram.Internal.Eval.Resolve3
public import Diagram.Internal.Eval.Ichg
public import Diagram.Internal.Eval.Ctr
public import Diagram.Internal.Eval.Resolve3H
public import Diagram.Internal.Eval.GrayCoh
public import Diagram.Internal.Eval.CtrG
public import Diagram.Internal.Eval.HeightSep
public import Diagram.Internal.Eval.GComp
public import Diagram.Internal.Eval.Resolve
public import Diagram.Internal.Eval.Place
public import Diagram.Internal.Eval.Chain
public import Diagram.Internal.Eval.ResolveTyped
public import Diagram.Internal.Eval.Normal
public import Diagram.Internal.Eval.IdLevel
public import Diagram.Internal.Eval.Unit1
public import Diagram.Internal.Eval.Unit2
public import Diagram.Internal.Eval.UnitDec
public import Diagram.Internal.Eval.Unit3
public import Diagram.Internal.Eval.Unit4
public import Diagram.Internal.Eval.Unit5
public import Diagram.Internal.Eval.Encode
public import Diagram.Internal.Eval.EncodeM
public import Diagram.Internal.Eval.Encode2
public import Diagram.Internal.Eval.NfGlob
public import Diagram.Internal.Eval.EncodeCheck
public import Diagram.Internal.Eval.EvalNF
public import Diagram.Internal.Eval.GSort
public import Diagram.Internal.Eval.MergeVal
public import Diagram.Internal.Eval.MergeSeg
public import Diagram.Internal.Eval.ReadMerge
public import Diagram.Internal.Eval.ResolveTyped3
public import Diagram.Internal.Eval.MergeSort
public import Diagram.Internal.Eval.StepsLand
public import Diagram.Internal.Eval.MergeCells
public import Diagram.Internal.Eval.Resolve3Main
public import Diagram.Internal.Eval.HeightSplice
public import Diagram.Internal.Eval.Window
public import Diagram.Internal.Eval.PairBook
public import Diagram.Internal.Eval.Resolve3Checked
public import Diagram.Internal.Eval.Classify3
public import Diagram.Internal.Eval.Resolve3Typed
public import Diagram.Internal.Eval.TreeCheck
public import Diagram.Internal.Eval.Model3H
public import Diagram.Internal.Eval.Sides
public import Diagram.Internal.Eval.Resolve3Final
public import Diagram.Internal.Eval.SpliceInv
public import Diagram.Internal.Eval.MergeCoverTyped
public import Diagram.Internal.Eval.GraySesqui
public import Diagram.Internal.Eval.SesquiEval
public import Diagram.Internal.Eval.Ev3Whisker
public import Diagram.Internal.Eval.Model4
public import Diagram.Internal.Eval.Resolve4
public import Diagram.Internal.Eval.GraySesquiI
public import Diagram.Internal.Eval.IchgS
public import Diagram.Internal.Eval.Shift4
public import Diagram.Internal.Eval.GSortS
public import Diagram.Internal.Eval.MergeValS
public import Diagram.Internal.Eval.GrayCohS
public import Diagram.Internal.Eval.StepShift
public import Diagram.Internal.Eval.IchgWhisk
public import Diagram.Internal.Eval.GStepsWhisk
public import Diagram.Internal.Eval.MergeWhisk
public import Diagram.Internal.Eval.MergeValWhisk
public import Diagram.Internal.Eval.SegsWhisk
public import Diagram.Internal.Eval.Model4H
public import Diagram.Internal.Eval.Resolve4H
public import Diagram.Internal.Eval.BlkS
public import Diagram.Internal.Eval.Ichg4
public import Diagram.Internal.Eval.Ichg4Val
public import Diagram.Internal.Eval.ThruVal
public import Diagram.Internal.Eval.Resolve4I

/-!
# Diagram.Internal.Eval — evaluation of internal diagrams in stated models (PLAN §7.1 K1)

The second semantics of K1, in dimensions `n ≤ 2`: stated models (`Eval.Model`), and the
evaluation and resolution of checked cells (`Eval.Eval`), the binary interchanger
(`Eval.Interchange`) and its form for any two consecutive disjoint events (`Eval.Order`) and for
any order of the events of a height (`Eval.Schedule`, `Eval.HeightSep`), Gray categories as the target in dimension 3 with 2-diagrams and 3-events evaluated there and 3-diagrams read as 3-events (`Eval.Gray`, `Eval.GrayEval`, `Eval.Model3`, `Eval.Resolve3`), the interchanger on event lists and the values of contractions, and the reading of 3-diagrams with interchanger steps (`Eval.Ichg`, `Eval.Ctr`, `Eval.Resolve3H`), Gray coherence for interchangers of events (`Eval.GrayCoh`), merge cones of 3-diagrams and the values of merge cospans (`Eval.CtrG`, `Eval.GSort`, `Eval.MergeVal`), cospans with several merge cones per leg and their reading (`Eval.MergeSeg`, `Eval.ReadMerge`), the validity of the sort of every disjoint merge cone (`Eval.MergeSort`), the cone-level parts of the one-cospan lemma (`Eval.StepsLand`, `Eval.MergeCells`), the resolution theorem and well-defined evaluation in dimension 3 from the checker-level facts that remain (`Eval.Resolve3Main`), the code of a source height of a merge cone as a splice (`Eval.HeightSplice`), the windows of the 3-cells of a merge cone from the checker (`Eval.Window`), the bookkeeping and pairing of the segments of a classified cospan (`Eval.PairBook`), the resolution theorem in dimension 3 from the classification and decidable presentation checks (`Eval.Resolve3Checked`), the resolution of the source of a typed 3-cell and the theorem from typing (`Eval.Resolve3Typed`), the codes of typed event lists and formation trees as checked codes, and whiskering of checked codes along the 0-boundary in every dimension (`Eval.TreeCheck`), the resolution of the sides of 3-dimensional declarations into heights, under which their obligations are not vacuous (`Eval.Sides`), the resolution theorem in dimension 3 from typing and presentation checks only (`Eval.Resolve3Final`), heights of several events (`Eval.Height`), and formation trees with the
whiskering coherence law (`Eval.GComp`), and the resolution theorem for checked, locally typed,
unit-free 2-diagrams (`Eval.Resolve`, `Eval.Place`, `Eval.Chain`, `Eval.ResolveTyped`), and N4
equivalence on normal codes (`Eval.Normal`) and on codes with identity levels (`Eval.IdLevel`), and deleting a weak-unit strand from a
2-code (`Eval.Unit1`, `Eval.Unit2`, `Eval.UnitDec`) and from a resolved cell, and N4 equivalence
on resolved cells with weak units (`Eval.Unit3`, `Eval.Unit4`, `Eval.Unit5`), and the encoding of
dense diagrams and globular maps as codes (`Eval.Encode`, `Eval.EncodeM`, `Eval.Encode2`), with globular normal forms (`Eval.NfGlob`) and checked
encodings (`Eval.EncodeCheck`), and evaluation through the normal form (`Eval.EvalNF`), and Gray-enriched sesquicategories as the target in dimension 4, with 2-diagrams and 3-events evaluated there and the whiskering coherence law for 3-events, 4-events with their values and models in dimension 4, the reading and evaluation of checked 4-cells, the interchanger of 2-cells along a 0-cell with its values on events, a model in dimension 4 with non-trivial 4-cells, the values of contractions, sorts, merge cospans and cospan steps of 3-diagrams there, the interchanger of two far-apart 3-events, cospan steps shifted into a larger 3-diagram, the interchanger, reorderings, the cone part of merge cospans, merge cospans, segments and cospan steps whiskered by 1-cells, 4-events on lists of cospan steps with their values and models, the reading and evaluation of checked 4-cells whose 3-slices are lists of cospan steps, the block interchanger with its naturality and braid 4-cells, the code, reading and value of interchangers of steps in 4-diagrams, and the reading and evaluation of checked 4-cells with 4-events and interchangers, and the value of a contraction of two one-event heights as the block interchanger (`Eval.GraySesqui`, `Eval.SesquiEval`, `Eval.Ev3Whisker`, `Eval.Model4`, `Eval.Resolve4`, `Eval.GraySesquiI`, `Eval.IchgS`, `Eval.Shift4`, `Eval.GSortS`, `Eval.MergeValS`, `Eval.GrayCohS`, `Eval.StepShift`, `Eval.IchgWhisk`, `Eval.GStepsWhisk`, `Eval.MergeWhisk`, `Eval.MergeValWhisk`, `Eval.SegsWhisk`, `Eval.Model4H`, `Eval.Resolve4H`, `Eval.BlkS`, `Eval.Ichg4`, `Eval.Ichg4Val`, `Eval.Resolve4I`, `Eval.ThruVal`). See `docs-notes/K1-eval.md`.
-/
