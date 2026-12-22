module

public import Diagram.Typing.Point
public import Diagram.Typing.Label
public import Diagram.Typing.Decode
public import Diagram.Typing.DecodeFast
public import Diagram.Typing.Nbhd
public import Diagram.Typing.NbhdOrder
public import Diagram.Typing.NbhdMin
public import Diagram.Typing.Typed
public import Diagram.Typing.Sound
public import Diagram.Typing.SoundMor
public import Diagram.Typing.DecComp
public import Diagram.Typing.DecInj
public import Diagram.Typing.SoundAll
public import Diagram.Typing.PointDec
public import Diagram.Typing.Degen
public import Diagram.Typing.Pullback
public import Diagram.Typing.DegInv
public import Diagram.Typing.Decide
public import Diagram.Typing.Formation
public import Diagram.Typing.ConesTyped
public import Diagram.Typing.Cover
public import Diagram.Typing.ConeSpec
public import Diagram.Typing.CheckExt
public import Diagram.Typing.ConeApex
public import Diagram.Typing.Lawful
public import Diagram.Typing.ConeBdry
public import Diagram.Typing.Orient
public import Diagram.Typing.OrientCone
public import Diagram.Typing.OrientAgree
public import Diagram.Typing.OrientBubble
public import Diagram.Typing.OrientRestrict
public import Diagram.Typing.CancelRows
public import Diagram.Typing.OrientBubbleCheck
public import Diagram.Typing.WhiskerDec
public import Diagram.Typing.WhiskerDecL
public import Diagram.Typing.Tensor
public import Diagram.Typing.Attach
public import Diagram.Typing.WhiskerDecAt
public import Diagram.Typing.AttachTyped
public import Diagram.Typing.Rigid
public import Diagram.Typing.RegMin
public import Diagram.Typing.UnitDel
public import Diagram.Typing.UnitDelM
public import Diagram.Typing.UnitDel2
public import Diagram.Typing.RegMinTyped
public import Diagram.Typing.ConesNormal
public import Diagram.Typing.Words
public import Diagram.Typing.ConeNbhd
public import Diagram.Typing.ConeCode
public import Diagram.Typing.ConeAtomic
public import Diagram.Typing.PointKind
public import Diagram.Typing.ConeNbhd3
public import Diagram.Typing.CodeWin
public import Diagram.Typing.ConeWin1
public import Diagram.Typing.CodeWin2
public import Diagram.Typing.ConeWin2
public import Diagram.Typing.ConeCode3
public import Diagram.Typing.ConeAtomic3
public import Diagram.Typing.KeepDim3
public import Diagram.Typing.SingSlice
public import Diagram.Typing.CompKeep
public import Diagram.Typing.ColCov
public import Diagram.Typing.PassiveCovTyped
public import Diagram.Typing.ColAtomic
public import Diagram.Typing.ColCovSet
public import Diagram.Typing.ColCovTyped
public import Diagram.Typing.ColAtomicProof
public import Diagram.Typing.ColAtomicShape
public import Diagram.Typing.ColWin
public import Diagram.Typing.CompWin
public import Diagram.Typing.ShiftComp
public import Diagram.Typing.AttachUp
public import Diagram.Typing.CheckCtx
public import Diagram.Typing.WhiskChecks
public import Diagram.Typing.AttachSource

/-! # K2: reference typing

The label level of a signature with typed ports (`Label`), decoding of sparse codes to dense
zigzags over it (`Decode`), minimal neighbourhoods of points (`Nbhd`; the order on points and the proof that `nbhd` is the
minimal neighbourhood in `NbhdOrder`, `NbhdMin`), and the local
well-typedness predicate `LocalTyped` with its decision procedure `checkLocal` (`Typed`), the
map-level pullback theory (`Pullback`) and invariance of local typing under degeneracies
(`Degen`, `DegInv`), and formation rules that preserve it (`Formation`; right whiskering in
`Whisker`, `WhiskerDec`; left whiskering in `WhiskerL`, `WhiskerDecL`; the horizontal composite in `Tensor`; attaching at the target in `Attach`; whiskering along the `m`-boundary in every dimension in
`WhiskerAt`, `WhiskerDecAt`; whiskered codes are checked in `CheckLift`,
`CheckWhisker`; embeddings of 1-diagrams in `Embed`; typed boundaries in `Boundary`; typed
atomic cones in `ConesTyped`; what compilation records about atomic cones in `ConeSpec`; checks
over extended signatures in `CheckExt`; the apex of atomic cones and non-degeneracy in
`ConeApex`, and the theorems without the non-degeneracy hypothesis in `Lawful`; atomic cones
typed from typed boundaries in `ConeBdry`; negative and zero orientations of invertible
generators in `Orient`, and the inverse of an atomic cone typed in `OrientCone`; the bubble typed once checked in
`OrientBubble`; zero-transforming codes without cancellation steps in `OrientRestrict`, and the
label row of a cancellation step in `CancelRows`; the bubble checked, so typed unconditionally,
in `OrientBubbleCheck`; attach and
tensor from checks alone in `AttachTyped`; composing shifts in
`ShiftComp`); unit-free diagrams are normal (`Rigid`), deleting the weak units of a 1-diagram
(`UnitDel`) and along globular maps (`UnitDelM`), normal 2-diagrams have no weak unit in a slice
(`UnitDel2`), regular points of regular slices that are 0-cells (`RegMin`), which holds for typed
2-diagrams (`RegMinTyped`), normal atomic cones (`ConesNormal`),
cospans of typed 1-diagrams are words (`Words`), and cones of typed 2-diagrams are atomic
(`ConeNbhd`, `ConeCode`, `ConeAtomic`); the two kinds of typed point in every dimension
(`PointKind`).
See `docs-notes/K2-typing.md`. -/
