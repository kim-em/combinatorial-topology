module

public import Diagram.Typing.Point
public import Diagram.Typing.Label
public import Diagram.Typing.Decode
public import Diagram.Typing.Nbhd
public import Diagram.Typing.Typed
public import Diagram.Typing.Sound
public import Diagram.Typing.SoundMor
public import Diagram.Typing.DecComp
public import Diagram.Typing.DecInj
public import Diagram.Typing.SoundAll

/-! # K2: reference typing

The label level of a signature with typed ports (`Label`), decoding of sparse codes to dense
zigzags over it (`Decode`), minimal neighbourhoods of points (`Nbhd`), and the local
well-typedness predicate `LocalTyped` with its decision procedure `checkLocal` (`Typed`).
See `docs-notes/K2-typing.md`. -/
