# M4: rigid and pivotal adapters (glyphs in the editor; twist, ribbon and trace templates)

PLAN §8.1 (the "Rigid, pivotal, ribbon" row of the second table), §9.2 (stable glyphs), §10.2 M4.

## Editor: cups and caps

Templates already declared glyphs (`glyph coevaluation "cup"` in `RigidPairing` and
`RigidDuals`, `glyph unit "cup"` in `BicatAdjunction`), but nothing reached the scene, so cups
and caps were drawn as boxes. Now:

- **Scene.** `Diagram/Widget/Scene.lean` adds an optional `glyph?` to every atom layer. Its
  value is the shape that a registered template declares explicitly for the generator whose head
  constant is the atom's head. The field is omitted when there is none, so scenes of other goals
  are unchanged. The schema stays at version 2 because the field is additive; the schema comment
  documents it.
- **Panel.**
  - `widget/src/scene.ts` gains `isTurn`. A `cup` with no inputs, or a `cap` with no outputs, is
    a turning point.
  - Its strands are drawn as arcs that leave the turning point horizontally (`Segment.bend`).
  - The node is a small hit target (as for crossings) with a side label, not a box.
  - The bundle is rebuilt.
- **Tests.**
  - `Tests/Widget/Glyphs.lean` checks the scenes of a snake, of an adjunction in a bicategory,
    and of an atom with no template (no glyph).
  - The browser harness opens `widget/test/fixtures/Rigid.lean` and checks that both nodes carry
    `data-glyph` and have no box (screenshot `rigid.png`).

## Tau Ceti: twist, ribbon and trace templates

`fct/DiagramTauCeti/Ribbon.lean` adds three templates:

- `Balanced C` binds `TauCeti.BalancedCategory` and extends `BraidedMonoidal`. The twist enters
  diagrams through `twistHom X : X ⟶ X` and `twistInv`. These are needed because the component
  `twist.hom.app X` has type `(𝟭 C).obj X ⟶ (𝟭 C).obj X`, which the layered reifier does not
  unfold. Laws: naturality, the balancing axiom, `θ_𝟙 = 𝟙`, and the inverse pair.
- `Ribbon C` extends `Balanced C` and `RigidDuals C`, and adds the ribbon law alone:
  `θ_{Xᘁ} = (θ_X)ᘁ`. The twist and the ribbon law are kept separate, as PLAN asks.
- `PivotalTrace C` extends `Pivotal C`. It has the left and right traces as scalar families,
  their definitions as loops, orientation reversal and cyclicity.

`fct/DiagramTauCeti/Examples/Ribbon.lean` covers:

- **A twist with orientation reversed.** `twist_cap` and `twist_cup` each take the ribbon move,
  one rotation move, and `diagram_close`.
- **Negative test.** Without `[RibbonCategory C]`, the ribbon move fails and the rotation alone
  does not close the goal.
- **A trace with orientation reversed.** `leftTrace θ_{Xᘁ} = rightTrace θ_X`, from the ribbon
  law and `PivotalTrace.leftTrace_mate`. That orientation reversal of traces is the theorem that
  `Reproofs/PivotalTrace.lean` re-proves by rotation moves (`leftTrace_rightAdjointMate`).
- `twist_slide`, which is naturality.

## Not done here

- Bookkeeping of the winding of iterated duals beyond `φ` (audit §2, gap 2).
- Inserting a cup/cap pair from the editor palette. The palette already offers the snake laws
  read backwards through `diagram_insert`.
