/*
 * Scene schema `diagram.scene` v2 (mirrors `Diagram/Widget/Scene.lean`), a deterministic layered
 * layout for 2D string diagrams, slicing, and the selection model.  Pure functions only, so the
 * layout can be tested without a browser.
 */

export const SCENE_SCHEMA = 'diagram.scene'
export const SCENE_VERSION = 2
export const PROTOCOL_VERSION = 3

export interface Wire { id: number; label: string; sort: 'C' | 'D' | 'U' | string }
export interface Layer {
  index: number; label: string; term: string; kind: 'atom' | 'scalar' | 'structural' | string
  left: number; inputs: number[]; outputs: number[]
  /** literal views: the canonical layer this layer is */
  canon?: number
  /** braiding: number of inputs in the first block */
  braid?: number
  braidOver?: 'first' | 'second' | string
  /** structural layers of literal views: the cut of the canonical diagram the layer sits in
   * (after canonical layer `cut`, with `cutWire` non-unit wires on its left) */
  cut?: number; cutWire?: number
  /** the template glyph of the atom's generator (`cup`, `cap`, …), when one is declared */
  glyph?: string
}
export interface SubDiagram {
  wires: Wire[]; boundaries: number[][]; layers: Layer[]; error?: string
  /** bicategories: the objects between the wires of each boundary (`length + 1` per boundary) */
  regions?: string[][]
}
export interface ScalarView { layer: number; diagram: SubDiagram; structural?: SubDiagram }
export interface Side extends SubDiagram {
  name: 'lhs' | 'rhs' | string
  structural?: SubDiagram
  scalars?: ScalarView[]
}
export interface GoalScene {
  index: number; mode: 'monoidal' | 'action' | string; goal: string; fingerprint: string
  sides: Side[]; error?: string
}
export interface Scene {
  schema: string; version: number; protocol: number; uri: string; docVersion: number
  palette: string[]; registryLaws?: number; goals: GoalScene[]; error?: string
  /** The server-owned token of this view, presented by every preview and edit request. */
  snapshot: string
  /** Why the document cannot be edited, if it cannot: the panel offers no Insert. */
  readOnly?: string
}

/** Validate one diagram; returns an error message or `undefined`. */
export function validateSub(d: SubDiagram, name: string): string | undefined {
  if (d.error && d.layers.length === 0) return undefined
  const n = d.layers.length
  if (d.boundaries.length !== n + 1) return `${name}: expected ${n + 1} boundaries`
  const ids = new Set(d.wires.map(w => w.id))
  for (const b of d.boundaries) for (const w of b)
    if (!ids.has(w)) return `${name}: unknown wire ${w}`
  for (const l of d.layers) {
    const before = d.boundaries[l.index - 1], after = d.boundaries[l.index]
    if (!before || !after) return `${name}: layer ${l.index} out of range`
    const slice = before.slice(l.left, l.left + l.inputs.length)
    if (slice.length !== l.inputs.length || slice.some((w, k) => w !== l.inputs[k]))
      return `${name}: layer ${l.index} inputs do not match its boundary`
    const out = after.slice(l.left, l.left + l.outputs.length)
    if (out.some((w, k) => w !== l.outputs[k]))
      return `${name}: layer ${l.index} outputs do not match its boundary`
  }
  if (d.regions && (d.regions.length !== d.boundaries.length ||
      d.regions.some((r, k) => r.length !== d.boundaries[k].length + 1)))
    return `${name}: regions do not match the boundaries`
  return undefined
}

/** Validate a scene received from the server; returns an error message or `undefined`. */
export function validateScene(s: any): string | undefined {
  if (!s || s.schema !== SCENE_SCHEMA) return `not a ${SCENE_SCHEMA} document`
  if (s.version !== SCENE_VERSION)
    return `scene version ${s.version} is not supported (client reads ${SCENE_VERSION})`
  if (s.protocol !== PROTOCOL_VERSION)
    return `protocol ${s.protocol} is not supported (client speaks ${PROTOCOL_VERSION})`
  return validateGoals(s.goals)
}

export function validateGoals(goals: any): string | undefined {
  if (!Array.isArray(goals)) return 'scene has no goals array'
  for (const g of goals) for (const side of g.sides ?? []) {
    if (side.error) continue
    const e = validateSub(side, `side ${side.name}`)
      ?? (side.structural && validateSub(side.structural, `side ${side.name} (structural view)`))
      ?? (side.scalars ?? []).map((sc: ScalarView) =>
        validateSub(sc.diagram, `side ${side.name}, scalar ${sc.layer}`)).find((x: any) => x)
    if (e) return e
  }
  return undefined
}

export interface Point { x: number; y: number }
export interface PlacedNode { layer: Layer; x: number; y: number; w: number; h: number }
export interface Segment {
  wire: number; from: Point; to: Point
  /** the layer (position in the diagram, 1-based) the segment crosses; 0/n+1 for the stubs */
  row: number
  /** drawn in front (the over-strand of a crossing) */
  over?: boolean
  /** the boundary point at the upper end, if any: boundary `k`, position `pos` */
  fromB?: { k: number; pos: number }
  /** the boundary point at the lower end, if any */
  toB?: { k: number; pos: number }
  /** a strand of a cup or cap: it leaves the turning point horizontally */
  bend?: boolean
}
export interface BoundaryPoint { k: number; pos: number; wire: number; x: number; y: number }
export interface SideLayout {
  width: number; height: number; nodes: PlacedNode[]; segments: Segment[]
  points: BoundaryPoint[]
  sourceLabels: { wire: number; x: number; y: number }[]
  targetLabels: { wire: number; x: number; y: number }[]
  /** bicategories: object labels in the regions between wires */
  regionLabels: { k: number; pos: number; label: string; x: number; y: number }[]
}

export interface LayoutOptions { dx: number; dy: number; margin: number; charWidth: number }
export const defaultLayout: LayoutOptions = { dx: 44, dy: 52, margin: 26, charWidth: 7.5 }

/** Short glyph for a structural isomorphism. */
export function structuralGlyph(label: string): string {
  const inv = label.includes('.inv') || label.includes('⁻¹')
  if (label.includes('αₗ') || label.includes('α_')) return inv ? 'α⁻¹' : 'α'
  if (label.includes('λₗ') || label.includes('λ_')) return inv ? 'λ⁻¹' : 'λ'
  if (label.includes('ρ_')) return inv ? 'ρ⁻¹' : 'ρ'
  if (label.includes('⊗𝟙') || label.includes('MonoidalCoherence')) return '≅'
  return fitLabel(label, 8)
}

/** Is the layer a turning point of a strand (a cup or a cap glyph), drawn without a box? */
export function isTurn(l: Layer): boolean {
  return (l.glyph === 'cup' && l.inputs.length === 0) || (l.glyph === 'cap' && l.outputs.length === 0)
}

/** The characters of `s` as the user sees them (grapheme clusters: a base and its combining
marks, an emoji sequence), never splitting a surrogate pair. */
export function graphemes(s: string): string[] {
  const Seg = (Intl as any).Segmenter
  if (Seg) return Array.from(new Seg(undefined, { granularity: 'grapheme' }).segment(s), (x: any) => x.segment as string)
  const out: string[] = []
  for (const c of s) {
    if (out.length && /^[\p{M}\u200d\ufe0f]$/u.test(c)) out[out.length - 1] += c
    else out.push(c)
  }
  return out
}

/** Columns taken by one grapheme: 2 for a wide one (CJK, Hangul, fullwidth forms, emoji), 0 for
a lone mark, 1 otherwise. */
function graphemeColumns(g: string): number {
  const c = g.codePointAt(0) ?? 0
  if (/^[\p{M}\p{Cf}]+$/u.test(g)) return 0
  if ((c >= 0x1100 && c <= 0x115f) || (c >= 0x2e80 && c <= 0xa4cf) || (c >= 0xac00 && c <= 0xd7a3) ||
      (c >= 0xf900 && c <= 0xfaff) || (c >= 0xfe30 && c <= 0xfe4f) || (c >= 0xff00 && c <= 0xff60) ||
      (c >= 0xffe0 && c <= 0xffe6) || (c >= 0x1f300 && c <= 0x1faff) || (c >= 0x20000 && c <= 0x3fffd) ||
      /\p{Extended_Pictographic}/u.test(g)) return 2
  return 1
}

/** Display width of a label, in columns (`graphemeColumns`): not its length in UTF-16 units. */
export function labelColumns(s: string): number {
  return graphemes(s).reduce((n, g) => n + graphemeColumns(g), 0)
}

/** Labels longer than this many columns are drawn shortened (the full term is in the tooltip,
the accessible name and the layer list). */
export const MAX_LABEL_COLUMNS = 24

/** `label`, shortened to at most `max` columns at a grapheme boundary, ending in `…`. */
export function fitLabel(label: string, max = MAX_LABEL_COLUMNS): string {
  if (labelColumns(label) <= max) return label
  let out = '', n = 0
  for (const g of graphemes(label)) {
    const w = graphemeColumns(g)
    if (n + w > max - 1) break
    out += g; n += w
  }
  return out + '…'
}

/** Label drawn for a layer. */
export function nodeLabel(l: Layer): string {
  if (l.kind === 'structural') return structuralGlyph(l.label)
  if (l.braid !== undefined) return l.label.includes('.inv') ? 'β⁻¹' : 'β'
  return fitLabel(l.label)
}

/**
 * Deterministic layered layout: boundary `k` sits at height `margin + k·dy`; its wires are
 * spaced `dx` apart, centred on the widest boundary.  A node sits half-way between its
 * boundaries, horizontally at the mean of its input and output positions.  Strands that pass a
 * layer are drawn as smooth curves between their positions at consecutive boundaries; the
 * strands of a crossing pass through it, permuted, and its front block is marked `over`.
 */
export function layoutSide(side: SubDiagram, opt: LayoutOptions = defaultLayout): SideLayout {
  const bs = side.boundaries
  const maxW = Math.max(1, ...bs.map(b => b.length), ...side.layers.map(l => 1 + l.left))
  // wide enough for the wires and for every (centred) box label
  const labelW = Math.max(0, ...side.layers.map(l =>
    l.braid !== undefined || l.kind === 'structural' || isTurn(l) ? 0 : labelColumns(nodeLabel(l)) * opt.charWidth + 12))
  const width = Math.max(opt.margin * 2 + maxW * opt.dx, labelW + opt.margin * 2)
  const height = opt.margin * 2 + Math.max(1, side.layers.length) * opt.dy + opt.dy * 0.6
  const top = opt.margin + opt.dy * 0.3
  const cx = width / 2
  const xAt = (b: number[], i: number) => cx + (i - (b.length - 1) / 2) * opt.dx
  const yAt = (k: number) => top + k * opt.dy
  const nodes: PlacedNode[] = []
  const segments: Segment[] = []
  const points: BoundaryPoint[] = []
  bs.forEach((b, k) => b.forEach((wire, pos) => points.push({ k, pos, wire, x: xAt(b, pos), y: yAt(k) })))
  side.layers.forEach((l, idx) => {
    const k = idx + 1
    const before = bs[k - 1], after = bs[k]
    const ys = yAt(k - 1), ye = yAt(k), ym = (ys + ye) / 2
    const xs = [
      ...l.inputs.map((_, j) => xAt(before, l.left + j)),
      ...l.outputs.map((_, j) => xAt(after, l.left + j)),
    ]
    // a node with no strands (a scalar 𝟙 ⟶ 𝟙) sits at its slot
    const nx = xs.length ? xs.reduce((a, b) => a + b, 0) / xs.length
      : cx + (l.left - (before.length - 1) / 2 - 0.5) * opt.dx
    const label = nodeLabel(l)
    const isBraid = l.braid !== undefined
    const turn = isTurn(l)
    const w = isBraid || turn ? 16 : l.kind === 'structural' && xs.length > 1
      ? Math.max(...xs) - Math.min(...xs) + 16
      : Math.max(24, labelColumns(label) * opt.charWidth + 12)
    const h = isBraid || turn ? 16 : l.kind === 'structural' ? 10 : 22
    nodes.push({ layer: l, x: nx, y: ym, w, h })
    const consumed = new Set(l.inputs), produced = new Set(l.outputs)
    const front = new Set<number>()
    if (isBraid) {
      const p = l.braid!
      const block = l.braidOver === 'second' ? l.inputs.slice(p) : l.inputs.slice(0, p)
      block.forEach(w => front.add(w))
    }
    before.forEach((wire, i) => {
      const fromB = { k: k - 1, pos: i }
      if (consumed.has(wire) && !produced.has(wire)) {
        segments.push({ wire, row: k, fromB, from: { x: xAt(before, i), y: ys }, to: { x: nx, y: ym },
          bend: turn || undefined })
      } else {
        const j = after.indexOf(wire)
        if (j >= 0) segments.push({ wire, row: k, fromB, toB: { k, pos: j }, over: front.has(wire) || undefined,
          from: { x: xAt(before, i), y: ys }, to: { x: xAt(after, j), y: ye } })
      }
    })
    after.forEach((wire, j) => {
      if (produced.has(wire) && !consumed.has(wire))
        segments.push({ wire, row: k, toB: { k, pos: j }, from: { x: nx, y: ym }, to: { x: xAt(after, j), y: ye },
          bend: turn || undefined })
    })
  })
  const b0 = bs[0] ?? [], bn = bs[bs.length - 1] ?? []
  const n = side.layers.length
  const y0 = yAt(0), yn = yAt(n)
  b0.forEach((wire, i) => segments.push({ wire, row: 0, toB: { k: 0, pos: i }, from: { x: xAt(b0, i), y: y0 - opt.dy * 0.3 }, to: { x: xAt(b0, i), y: y0 } }))
  bn.forEach((wire, i) => segments.push({ wire, row: n + 1, fromB: { k: n, pos: i }, from: { x: xAt(bn, i), y: yn }, to: { x: xAt(bn, i), y: yn + opt.dy * 0.3 } }))
  // region labels: at every boundary whose regions differ from the previous one
  const regionLabels: SideLayout['regionLabels'] = []
  const rs = side.regions
  if (rs && rs.length === bs.length) bs.forEach((b, k) => {
    const r = rs[k]
    if (r.length !== b.length + 1) return
    if (k > 0 && rs[k - 1].join('\u0000') === r.join('\u0000') && bs[k - 1].length === b.length) return
    r.forEach((label, pos) => regionLabels.push({ k, pos, label,
      x: b.length === 0 ? cx : xAt(b, pos) - opt.dx / 2, y: yAt(k) }))
  })
  return {
    width, height, nodes, segments, points, regionLabels,
    sourceLabels: b0.map((wire, i) => ({ wire, x: xAt(b0, i), y: y0 - opt.dy * 0.3 })),
    targetLabels: bn.map((wire, i) => ({ wire, x: xAt(bn, i), y: yn + opt.dy * 0.3 })),
  }
}

/** The part of a diagram between boundaries `i-1` and `j` (layers `i..j`, 1-based).  Layer
 * indices are kept, so a click on a sliced layer still names the same layer. */
export function sliceSub(d: SubDiagram, i: number, j: number): SubDiagram {
  const lo = Math.max(1, i), hi = Math.min(d.layers.length, j)
  if (lo > hi) return d
  return { ...d, layers: d.layers.slice(lo - 1, hi), boundaries: d.boundaries.slice(lo - 1, hi + 1),
    regions: d.regions?.slice(lo - 1, hi + 1) }
}

/** The control points of a segment's cubic: vertical tangents at both ends, except that a
 * strand of a cup or cap is horizontal at the turning point (so the two strands form an arc). */
function controls(s: Segment): [Point, Point] {
  const my = (s.from.y + s.to.y) / 2
  if (s.bend) {
    // the turning point is the end that is not on a boundary
    return s.fromB === undefined
      ? [{ x: s.to.x, y: s.from.y }, { x: s.to.x, y: s.from.y }]
      : [{ x: s.from.x, y: s.to.y }, { x: s.from.x, y: s.to.y }]
  }
  return [{ x: s.from.x, y: my }, { x: s.to.x, y: my }]
}

/** The point at parameter `t` of a segment's cubic (see `segmentPath`). */
export function segmentAt(s: Segment, t: number): Point {
  const [c1, c2] = controls(s)
  const u = 1 - t
  const b = (p0: number, p1: number, p2: number, p3: number) =>
    u * u * u * p0 + 3 * u * u * t * p1 + 3 * u * t * t * p2 + t * t * t * p3
  return { x: b(s.from.x, c1.x, c2.x, s.to.x), y: b(s.from.y, c1.y, c2.y, s.to.y) }
}

/** A selectable strand: position `pos` of boundary `k`. */
export interface StrandTarget { k: number; pos: number; wire: number; dist: number }

/**
 * The strands within `r` of a point, nearest first, each once.  A segment names the boundary
 * point at its upper end (or, for a strand that starts at a node, its lower end).  Used to pick
 * between overlapping strands: repeated clicks at one spot cycle through this list.
 */
export function strandsNear(L: SideLayout, p: Point, r = 6): StrandTarget[] {
  const best = new Map<string, StrandTarget>()
  const offer = (k: number, pos: number, wire: number, dist: number) => {
    if (dist > r) return
    const key = `${k}.${pos}`
    const old = best.get(key)
    if (!old || dist < old.dist) best.set(key, { k, pos, wire, dist })
  }
  for (const q of L.points) offer(q.k, q.pos, q.wire, Math.hypot(q.x - p.x, q.y - p.y))
  for (const s of L.segments) {
    const b = s.fromB ?? s.toB
    if (!b) continue
    let d = Infinity
    for (let i = 0; i <= 24; i++) {
      const q = segmentAt(s, i / 24)
      d = Math.min(d, Math.hypot(q.x - p.x, q.y - p.y))
    }
    offer(b.k, b.pos, s.wire, d)
  }
  return [...best.values()].sort((a, b) => a.dist - b.dist || a.k - b.k || a.pos - b.pos)
}

/** SVG path for a strand segment: a vertical-tangent cubic. */
export function segmentPath(s: Segment): string {
  const [c1, c2] = controls(s)
  const f = (n: number) => n.toFixed(1)
  return `M ${f(s.from.x)} ${f(s.from.y)} C ${f(c1.x)} ${f(c1.y)}, ${f(c2.x)} ${f(c2.y)}, ${f(s.to.x)} ${f(s.to.y)}`
}

/** A stable colour per wire label (a fixed palette indexed by a string hash). */
const PALETTE = ['#4e79a7', '#f28e2b', '#59a14f', '#e15759', '#76b7b2', '#b07aa1', '#edc948', '#9c755f']
export function wireColour(label: string, sort: string): string {
  if (sort === 'D') return '#7f7f7f'
  if (sort === 'U') return '#b0b0b0'
  let h = 0
  for (const c of label) h = (h * 31 + c.codePointAt(0)!) >>> 0
  return PALETTE[h % PALETTE.length]
}

/**
 * A selection on one side of one goal, always in the *canonical* numbering:
 * * `layers` (1-based, increasing): a range or a set of layers;
 * * with `scalar = k`: layers of the diagram inside scalar layer `k`;
 * * with `boundary = k` and `wire = n`: the strand at position `n` below layer `k` (`layers` empty).
 */
export interface Selection {
  goal: number; side: string; layers: number[]
  scalar?: number; boundary?: number; wire?: number
}

export type ClickMode = 'replace' | 'range' | 'toggle'

const sortUniq = (xs: number[]) => [...new Set(xs)].sort((a, b) => a - b)

/** Is a layer list a contiguous range? */
export function rangeOf(layers: number[]): [number, number] | undefined {
  if (layers.length === 0) return undefined
  const i = layers[0], j = layers[layers.length - 1]
  return layers.every((l, k) => l === i + k) ? [i, j] : undefined
}

/** Click on layer `k` (of scalar `scalar`, if given).  `range` (shift) extends to a range,
 * `toggle` (ctrl/cmd) adds or removes one layer (non-contiguous selections). */
export function clickLayer(sel: Selection | undefined, goal: number, side: string, k: number,
    mode: ClickMode, scalar?: number): Selection | undefined {
  const same = sel && sel.goal === goal && sel.side === side && sel.scalar === scalar &&
    sel.boundary === undefined && sel.layers.length > 0
  if (same && mode === 'range') {
    const lo = Math.min(sel!.layers[0], k), hi = Math.max(sel!.layers[sel!.layers.length - 1], k)
    return { goal, side, scalar, layers: Array.from({ length: hi - lo + 1 }, (_, t) => lo + t) }
  }
  if (same && mode === 'toggle' && scalar === undefined) {
    const has = sel!.layers.includes(k)
    const layers = has ? sel!.layers.filter(l => l !== k) : sortUniq([...sel!.layers, k])
    return layers.length ? { goal, side, layers } : undefined
  }
  if (same && sel!.layers.length === 1 && sel!.layers[0] === k) return undefined
  return { goal, side, scalar, layers: [k] }
}

/** Click on the strand at position `pos` of boundary `k`. */
export function clickStrand(sel: Selection | undefined, goal: number, side: string, k: number,
    pos: number): Selection | undefined {
  if (sel && sel.goal === goal && sel.side === side && sel.boundary === k && sel.wire === pos)
    return undefined
  return { goal, side, layers: [], boundary: k, wire: pos }
}

/** Layers whose nodes lie in a rectangle (region selection), as canonical indices. */
export function layersInRect(L: SideLayout, r: { x0: number; y0: number; x1: number; y1: number },
    canonical: (l: Layer) => number | undefined): number[] {
  const [xa, xb] = [Math.min(r.x0, r.x1), Math.max(r.x0, r.x1)]
  const [ya, yb] = [Math.min(r.y0, r.y1), Math.max(r.y0, r.y1)]
  const out: number[] = []
  for (const n of L.nodes) {
    if (n.x < xa || n.x > xb || n.y < ya || n.y > yb) continue
    const c = canonical(n.layer)
    if (c !== undefined) out.push(c)
  }
  return sortUniq(out)
}

/** Human description of a selection. */
export function describeSelection(sel: Selection): string {
  if (sel.boundary !== undefined) return `Selected ${sel.side} strand ${sel.wire} below layer ${sel.boundary}`
  const r = rangeOf(sel.layers)
  const what = r ? `layers ${r[0]}..${r[1]}` : `layers {${sel.layers.join(', ')}}`
  return sel.scalar !== undefined ? `Selected ${sel.side} scalar ${sel.scalar} ${what}` : `Selected ${sel.side} ${what}`
}
