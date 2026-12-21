import Diagram.Typing.Point
import Diagram.Typing.Label
import Diagram.Typing.Decode
import Diagram.Typing.Nbhd
import Diagram.Typing.Typed

/-! # K2: reference typing

The label level of a signature with typed ports (`Label`), decoding of sparse codes to dense
zigzags over it (`Decode`), minimal neighbourhoods of points (`Nbhd`), and the local
well-typedness predicate `LocalTyped` with its decision procedure `checkLocal` (`Typed`).
See `docs-notes/K2-typing.md`. -/
