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
public import Diagram.Typing.ConeSpec
public import Diagram.Typing.CheckExt
public import Diagram.Typing.ConeApex
public import Diagram.Typing.WhiskerDec
public import Diagram.Typing.WhiskerDecL
public import Diagram.Typing.Tensor
public import Diagram.Typing.Attach
public import Diagram.Typing.WhiskerDecAt
public import Diagram.Typing.AttachTyped

/-! # K2: reference typing

The label level of a signature with typed ports (`Label`), decoding of sparse codes to dense
zigzags over it (`Decode`), minimal neighbourhoods of points (`Nbhd`; the order on points and the proof that `nbhd` is the
minimal neighbourhood in `NbhdOrder`, `NbhdMin`), and the local
well-typedness predicate `LocalTyped` with its decision procedure `checkLocal` (`Typed`), the
map-level pullback theory (`Pullback`) and invariance of local typing under degeneracies
(`Degen`, `DegInv`), and formation rules that preserve it (`Formation`; right whiskering in
`Whisker`, `WhiskerDec`; left whiskering in `WhiskerL`, `WhiskerDecL`; the horizontal composite in `Tensor`; attaching at the target in `Attach`; whiskering along the `m`-boundary in every dimension in
`WhiskerAt`, `WhiskerDecAt`; whiskered codes are checked in `CheckLift`,
`CheckWhisker`; embeddings of 1-diagrams in `Embed`; typed boundaries in `Boundary`; what compilation records
about atomic cones in `ConeSpec`; checks over extended signatures in `CheckExt`; the apex of atomic cones and
non-degeneracy in `ConeApex`; attach and
tensor from checks alone in `AttachTyped`).
See `docs-notes/K2-typing.md`. -/
