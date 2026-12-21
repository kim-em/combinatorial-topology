/*
 * Scene schema `diagram.scene` v1 (mirrors `Diagram/Widget/Scene.lean`) and a deterministic
 * layered layout for 2D string diagrams.  Pure functions only, so the layout can be tested
 * without a browser.
 */

export const SCENE_SCHEMA = 'diagram.scene'
export const SCENE_VERSION = 1
export const PROTOCOL_VERSION = 1

export interface Wire { id: number; label: string; sort: 'C' | 'D' | string }
export interface Layer {
  index: number; label: string; term: string; kind: 'atom' | 'scalar' | 'structural' | string
  left: number; inputs: number[]; outputs: number[]
}
export interface Side {
  name: 'lhs' | 'rhs' | string; wires: Wire[]; boundaries: number[][]; layers: Layer[]
  error?: string
}
export interface GoalScene {
  index: number; mode: 'monoidal' | 'action' | string; goal: string; fingerprint: string
  sides: Side[]; error?: string
}
export interface Scene {
  schema: string; version: number; protocol: number; uri: string; docVersion: number
  palette: string[]; goals: GoalScene[]; error?: string
}

/** Validate a scene received from the server; returns an error message or `undefined`. */
export function validateScene(s: any): string | undefined {
  if (!s || s.schema !== SCENE_SCHEMA) return `not a ${SCENE_SCHEMA} document`
  if (s.version !== SCENE_VERSION)
    return `scene version ${s.version} is not supported (client reads ${SCENE_VERSION})`
  if (s.protocol !== PROTOCOL_VERSION)
    return `protocol ${s.protocol} is not supported (client speaks ${PROTOCOL_VERSION})`
  if (!Array.isArray(s.goals)) return 'scene has no goals array'
  for (const g of s.goals) for (const side of g.sides ?? []) {
    if (side.error) continue
    const n = side.layers.length
    if (side.boundaries.length !== n + 1) return `side ${side.name}: expected ${n + 1} boundaries`
    const ids = new Set(side.wires.map((w: Wire) => w.id))
    for (const b of side.boundaries) for (const w of b)
      if (!ids.has(w)) return `side ${side.name}: unknown wire ${w}`
    for (const l of side.layers) {
      const before: number[] = side.boundaries[l.index - 1], after: number[] = side.boundaries[l.index]
      const slice = before.slice(l.left, l.left + l.inputs.length)
      if (slice.length !== l.inputs.length || slice.some((w, k) => w !== l.inputs[k]))
        return `side ${side.name}: layer ${l.index} inputs do not match its boundary`
      const out = after.slice(l.left, l.left + l.outputs.length)
      if (out.some((w, k) => w !== l.outputs[k]))
        return `side ${side.name}: layer ${l.index} outputs do not match its boundary`
    }
  }
  return undefined
}

export interface Point { x: number; y: number }
export interface PlacedNode { layer: Layer; x: number; y: number; w: number; h: number }
export interface Segment { wire: number; from: Point; to: Point }
export interface SideLayout {
  width: number; height: number; nodes: PlacedNode[]; segments: Segment[]
  /** wire id → x at each boundary (for labels) */
  sourceLabels: { wire: number; x: number; y: number }[]
  targetLabels: { wire: number; x: number; y: number }[]
}

export interface LayoutOptions { dx: number; dy: number; margin: number; charWidth: number }
export const defaultLayout: LayoutOptions = { dx: 44, dy: 52, margin: 26, charWidth: 7.5 }

/**
 * Deterministic layered layout: boundary `k` sits at height `margin + k·dy`; its wires are
 * spaced `dx` apart, centred on the widest boundary.  A node sits half-way between its
 * boundaries, horizontally at the mean of its input and output positions.  Strands that pass a
 * layer are drawn as smooth curves between their positions at consecutive boundaries.
 */
export function layoutSide(side: Side, opt: LayoutOptions = defaultLayout): SideLayout {
  const bs = side.boundaries
  const maxW = Math.max(1, ...bs.map(b => b.length), ...side.layers.map(l => 1 + l.left))
  const width = opt.margin * 2 + maxW * opt.dx
  const height = opt.margin * 2 + Math.max(1, side.layers.length) * opt.dy + opt.dy * 0.6
  const top = opt.margin + opt.dy * 0.3
  const cx = width / 2
  const xAt = (b: number[], i: number) => cx + (i - (b.length - 1) / 2) * opt.dx
  const yAt = (k: number) => top + k * opt.dy
  const nodes: PlacedNode[] = []
  const segments: Segment[] = []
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
    const label = l.kind === 'structural' ? structuralGlyph(l.label) : l.label
    const w = l.kind === 'structural' && xs.length > 1
      ? Math.max(...xs) - Math.min(...xs) + 16
      : Math.max(24, label.length * opt.charWidth + 12)
    const h = l.kind === 'structural' ? 10 : 22
    nodes.push({ layer: l, x: nx, y: ym, w, h })
    const consumed = new Set(l.inputs), produced = new Set(l.outputs)
    before.forEach((wire, i) => {
      if (consumed.has(wire) && !produced.has(wire)) {
        segments.push({ wire, from: { x: xAt(before, i), y: ys }, to: { x: nx, y: ym } })
      } else {
        const j = after.indexOf(wire)
        if (j >= 0) segments.push({ wire, from: { x: xAt(before, i), y: ys }, to: { x: xAt(after, j), y: ye } })
      }
    })
    after.forEach((wire, j) => {
      if (produced.has(wire) && !consumed.has(wire))
        segments.push({ wire, from: { x: nx, y: ym }, to: { x: xAt(after, j), y: ye } })
    })
  })
  const b0 = bs[0] ?? [], bn = bs[bs.length - 1] ?? []
  const y0 = yAt(0), yn = yAt(side.layers.length)
  b0.forEach((wire, i) => segments.push({ wire, from: { x: xAt(b0, i), y: y0 - opt.dy * 0.3 }, to: { x: xAt(b0, i), y: y0 } }))
  bn.forEach((wire, i) => segments.push({ wire, from: { x: xAt(bn, i), y: yn }, to: { x: xAt(bn, i), y: yn + opt.dy * 0.3 } }))
  return {
    width, height, nodes, segments,
    sourceLabels: b0.map((wire, i) => ({ wire, x: xAt(b0, i), y: y0 - opt.dy * 0.3 })),
    targetLabels: bn.map((wire, i) => ({ wire, x: xAt(bn, i), y: yn + opt.dy * 0.3 })),
  }
}

/** Short glyph for a structural isomorphism. */
export function structuralGlyph(label: string): string {
  if (label.includes('αₗ') || label.includes('α_')) return label.includes('.inv') ? 'α⁻¹' : 'α'
  if (label.includes('λₗ') || label.includes('λ_')) return label.includes('.inv') ? 'λ⁻¹' : 'λ'
  return label.length > 8 ? label.slice(0, 7) + '…' : label
}

/** SVG path for a strand segment: a vertical-tangent cubic. */
export function segmentPath(s: Segment): string {
  const my = (s.from.y + s.to.y) / 2
  const f = (n: number) => n.toFixed(1)
  return `M ${f(s.from.x)} ${f(s.from.y)} C ${f(s.from.x)} ${f(my)}, ${f(s.to.x)} ${f(my)}, ${f(s.to.x)} ${f(s.to.y)}`
}

/** A stable colour per wire label (a fixed palette indexed by a string hash). */
const PALETTE = ['#4e79a7', '#f28e2b', '#59a14f', '#e15759', '#76b7b2', '#b07aa1', '#edc948', '#9c755f']
export function wireColour(label: string, sort: string): string {
  if (sort === 'D') return '#7f7f7f'
  let h = 0
  for (const c of label) h = (h * 31 + c.codePointAt(0)!) >>> 0
  return PALETTE[h % PALETTE.length]
}

/** A selection of layers `i..j` (1-based, inclusive) on one side of one goal. */
export interface Selection { goal: number; side: string; i: number; j: number }

/** Click on layer `k`; with `extend`, grow the current selection on the same side. */
export function clickLayer(sel: Selection | undefined, goal: number, side: string, k: number,
    extend: boolean): Selection | undefined {
  if (extend && sel && sel.goal === goal && sel.side === side)
    return { goal, side, i: Math.min(sel.i, k), j: Math.max(sel.j, k) }
  if (sel && sel.goal === goal && sel.side === side && sel.i === k && sel.j === k) return undefined
  return { goal, side, i: k, j: k }
}
