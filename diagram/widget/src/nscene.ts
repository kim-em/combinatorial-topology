/*
 * Scene schema `diagram.nscene` v1 (mirrors `Diagram/Widget/NScene.lean`): the slices of an
 * internal n-diagram, fetched lazily by `Diagram.Widget.rpcSlice`.  Pure functions only.
 *
 * Every slice the viewer shows comes from the server, computed by `Diag.slices`; the client
 * never interpolates one.
 */

export const NSCENE_SCHEMA = 'diagram.nscene'
export const NSCENE_VERSION = 1

export interface NGen { id: number; name: string; dim: number }
export interface NAxis {
  depth: number; dim: number; heights: number; events: number[]; eventLabels: string[]
  /** per event: it checks with the slices below, at and above it as its boundary */
  eventsChecked?: boolean[]
  locked?: number
}
export interface NPoint { coord: number[]; gen: number; dim: number; ori: string; occ: number[] }
export interface NEdge { src: number; tgt: number; ident: boolean; port?: string }
export interface NSlice { dim: number; points: NPoint[]; edges: NEdge[]; truncated: boolean }
export interface NScene {
  schema: string; version: number; title: string; dim: number; gens: NGen[]; path: number[]
  axes: NAxis[]; slice?: NSlice; error?: string
}

/** Validate a scene received from the server; returns an error message or `undefined`. */
export function validateNScene(s: any): string | undefined {
  if (!s || s.schema !== NSCENE_SCHEMA) return `not a ${NSCENE_SCHEMA} document`
  if (s.version !== NSCENE_VERSION)
    return `nscene version ${s.version} is not supported (client reads ${NSCENE_VERSION})`
  if (!Array.isArray(s.path) || !Array.isArray(s.axes) || !Array.isArray(s.gens)) return 'malformed nscene'
  if (s.path.length > s.dim) return 'path longer than the dimension'
  for (const [k, a] of (s.axes as NAxis[]).entries()) {
    if (a.depth !== k || a.dim !== s.dim - k) return `axis ${k} is out of order`
    if (k < s.path.length && a.locked !== s.path[k]) return `axis ${k} is not locked at the path`
    if (a.locked !== undefined && !(a.locked >= 0 && a.locked < a.heights)) return `axis ${k}: locked height out of range`
  }
  const sl: NSlice | undefined = s.slice
  if (sl) {
    if (sl.dim !== s.dim - s.path.length) return 'slice has the wrong dimension'
    const n = sl.points.length
    for (const p of sl.points) {
      if (p.coord.length !== sl.dim) return 'a point has the wrong number of coordinates'
      if (p.occ.length !== s.dim || p.occ.some((h, i) => h !== (i < s.path.length ? s.path[i] : p.coord[i - s.path.length])))
        return 'a point occurrence is not path ++ coord'
    }
    for (const e of sl.edges) if (!(e.src >= 0 && e.src < n && e.tgt >= 0 && e.tgt < n)) return 'an edge leaves the slice'
  }
  return undefined
}

/** `R i` / `S i` for an interleaved height. */
export function heightName(h: number): string {
  return h % 2 === 0 ? `R${h / 2}` : `S${(h - 1) / 2}`
}

/** A breadcrumb: `dim 3 @ S0 · dim 2 @ R1`. */
export function breadcrumbs(axes: NAxis[]): string {
  return axes.filter(a => a.locked !== undefined).map(a => `dim ${a.dim} @ ${heightName(a.locked!)}`).join(' · ')
}

/** The generator name of a point. */
export function genName(s: NScene, gen: number): string {
  return s.gens.find(g => g.id === gen)?.name ?? `#${gen}`
}

/** A textual list view of a slice: one line per point of positive generator dimension. */
export function listView(s: NScene): string[] {
  if (!s.slice) return []
  return s.slice.points.filter(p => p.dim > 0).map(p =>
    `${p.coord.map(heightName).join(' ')}  ${genName(s, p.gen)}${p.ori === '-' ? '⁻¹' : p.ori === '0' ? '⁰' : ''} (dim ${p.dim})`)
}
