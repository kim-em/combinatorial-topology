module

public import FCT.Tangle.Sides
public import FCT.Tangle.Globular
public import FCT.Tangle.RawGlobular
public import FCT.Tangle.PullMaps
public import FCT.Tangle.Identities
public import FCT.Tangle.Automatic
public import FCT.Tangle.Penultimate
public import FCT.Tangle.Glue

/-!
# Globular tangles (Wei Chapter 4)

The tangle column of PLAN §5.2 W2.4: sides of towers and refinements (`FCT.Tangle.Sides`,
Wei Def 4.1–4.3), globularity (`FCT.Tangle.Globular`, Def 4.13–4.14) and raw globularity
(`FCT.Tangle.RawGlobular`, Lemma 4.15, with its converse and the functoriality of pullbacks in
`FCT.Tangle.PullMaps`) and the globular identities (`FCT.Tangle.Identities`, Thm 4.16), and automatic globularity of CMDs
(`FCT.Tangle.Automatic` and `FCT.Tangle.Penultimate`, Thm 4.17, Cor 4.18), and the concatenation of zigzags that gluing is built on (`FCT.Tangle.Glue`, Def 4.5).  Rows GE12–GE18 of
`docs/ReferenceResults.md`.
-/
