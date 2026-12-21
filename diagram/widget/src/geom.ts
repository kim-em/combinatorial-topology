/*
 * The shared adapter of PLAN §9.2 ("one adapter from the checked scene to indexed graphics
 * buffers, common to the SVG projections and the WebGL2 renderer"): an `NSlice` (the explosion
 * of a slice, from `diagram.nscene` v1) becomes typed arrays of laid-out points and segments.
 * The SVG slice view draws from these buffers, and so does the WebGL2 view.
 * Pure and deterministic: no DOM, no randomness, and ties are broken by index.
 *
 * Layout:
 * - Every coordinate but the innermost is used directly: the outermost is height (time),
 *   and in 3D the middle one is depth.
 * - Each line of points that agree on all outer coordinates is a row along the innermost axis.
 *   Its positions start at the raw heights and are relaxed towards the point's neighbours in
 *   the adjacent rows (along the explosion's incidences). Each round keeps the order within the
 *   row and a minimum gap, so the left-to-right order of ports is never changed.
 * - A point's `codim` is the number of its singular coordinates, capped by its generator's
 *   dimension. 0 is a region, 1 a wire (2D) or sheet (3D), 2 a vertex (2D) or line (3D), and
 *   3 a point (3D). This is the stratum it is drawn in. It carries no theorem meaning.
 */
import type { NSlice } from './nscene'

export interface Buffers {
  dim: number
  n: number
  /** layout position of each point: (x, y, z), in units of one interleaved height */
  pos: Float64Array
  /** pick id of each point: its index + 1 (0 is the background) */
  ids: Uint32Array
  codim: Uint8Array
  gen: Int32Array
  /** drawn segments: pairs of point indices (incidences between different rows whose ends
   * are both strata of positive codimension) */
  lines: Uint32Array
  /** the generator a segment belongs to: that of its lower-codimension end */
  lineGen: Int32Array
  /** the point a segment is picked as: its lower-codimension end */
  lineOwner: Uint32Array
  /** extent of the positions */
  min: [number, number, number]
  max: [number, number, number]
}

const ROUNDS = 24
const GAP = 1

const isOdd = (h: number) => h % 2 === 1

/** The codimension of the stratum a point is drawn in. */
export function codimOf(coord: number[], genDim: number): number {
  return Math.min(coord.filter(isOdd).length, genDim)
}

/** Lay out a slice and pack it into buffers. */
export function buildBuffers(s: NSlice): Buffers {
  const n = s.points.length, d = s.dim
  const pos = new Float64Array(3 * n)
  const ids = new Uint32Array(n), codim = new Uint8Array(n), gen = new Int32Array(n)
  s.points.forEach((p, i) => {
    ids[i] = i + 1
    codim[i] = codimOf(p.coord, p.dim)
    gen[i] = p.gen
  })
  // rows: points agreeing on all coordinates but the innermost, ordered by it
  const rows = new Map<string, number[]>()
  s.points.forEach((p, i) => {
    const key = p.coord.slice(0, -1).join(',')
    const r = rows.get(key)
    if (r) r.push(i); else rows.set(key, [i])
  })
  const rowList = [...rows.values()].map(r => r.sort((a, b) => s.points[a].coord[d - 1] - s.points[b].coord[d - 1]))
  const x = new Float64Array(n)
  for (const r of rowList) {
    const c = (r.length - 1) / 2
    r.forEach((i, k) => { x[i] = k - c })
  }
  // neighbours across rows
  const nb: number[][] = Array.from({ length: n }, () => [])
  const rowKey = (i: number) => s.points[i].coord.slice(0, -1).join(',')
  for (const e of s.edges) {
    if (d < 2 || rowKey(e.src) === rowKey(e.tgt)) continue
    nb[e.src].push(e.tgt); nb[e.tgt].push(e.src)
  }
  if (d >= 2) {
    for (let round = 0; round < ROUNDS; round++) {
      const t = Float64Array.from(x)
      for (let i = 0; i < n; i++) if (nb[i].length) {
        let m = 0
        for (const j of nb[i]) m += x[j]
        t[i] = 0.5 * x[i] + 0.5 * m / nb[i].length
      }
      for (const r of rowList) {
        // keep the order and the gap, then restore the row's mean
        const mean = r.reduce((a, i) => a + t[i], 0) / r.length
        for (let k = 1; k < r.length; k++) t[r[k]] = Math.max(t[r[k]], t[r[k - 1]] + GAP)
        const mean2 = r.reduce((a, i) => a + t[i], 0) / r.length
        for (const i of r) x[i] = t[i] - mean2 + mean
      }
    }
  }
  const min: [number, number, number] = [Infinity, Infinity, Infinity]
  const max: [number, number, number] = [-Infinity, -Infinity, -Infinity]
  s.points.forEach((p, i) => {
    // x innermost; y the outermost axis (height); z the middle axis of a 3-slice
    const px = d >= 1 ? x[i] : 0
    const py = d >= 2 ? p.coord[0] : 0
    const pz = d >= 3 ? p.coord[1] : 0
    pos[3 * i] = px; pos[3 * i + 1] = py; pos[3 * i + 2] = pz
    const v = [px, py, pz]
    for (let k = 0; k < 3; k++) { min[k] = Math.min(min[k], v[k]); max[k] = Math.max(max[k], v[k]) }
  })
  if (n === 0) { min.fill(0); max.fill(0) }
  const ls: number[] = [], lg: number[] = [], lo: number[] = []
  for (const e of s.edges) {
    if (d < 2 || rowKey(e.src) === rowKey(e.tgt)) continue
    if (codim[e.src] === 0 || codim[e.tgt] === 0) continue
    const owner = codim[e.src] <= codim[e.tgt] ? e.src : e.tgt
    ls.push(e.src, e.tgt); lg.push(gen[owner]); lo.push(owner)
  }
  return {
    dim: d, n, pos, ids, codim, gen, lines: Uint32Array.from(ls), lineGen: Int32Array.from(lg),
    lineOwner: Uint32Array.from(lo), min, max,
  }
}

/** The point a pick id names, or `undefined` for the background or a stale id. */
export function pickPoint(b: Buffers, id: number): number | undefined {
  return id >= 1 && id <= b.n ? id - 1 : undefined
}

/** Encode a pick id as an RGBA colour (for an id buffer) and back. */
export function idToRgba(id: number): [number, number, number, number] {
  return [id & 0xff, (id >>> 8) & 0xff, (id >>> 16) & 0xff, 255]
}
export function rgbaToId(r: number, g: number, b: number): number {
  return r | (g << 8) | (b << 16)
}

const PALETTE = ['#4e79a7', '#f28e2b', '#59a14f', '#e15759', '#76b7b2', '#b07aa1', '#edc948', '#9c755f',
  '#ff9da7', '#86bcb6']

/** A stable colour per generator id. */
export function genColour(gen: number): string {
  return PALETTE[((gen % PALETTE.length) + PALETTE.length) % PALETTE.length]
}
