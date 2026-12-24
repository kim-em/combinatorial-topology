/*
 * The 3D view of a 3-dimensional slice (PLAN §9.2 item 2): hand-written WebGL2, drawing from the
 * shared buffers of `./geom` (the same ones the SVG slices use).
 *
 * - Picking uses an id buffer. A second pass renders every pickable primitive into an
 *   offscreen framebuffer in the colour `idToRgba(pick id)`, and a click reads a 7×7
 *   neighbourhood there. The pick id names the precise occurrence, and the linked 2D slice
 *   (the slice at its outermost coordinate) is shown with that occurrence selected.
 * - Orbit by dragging and zoom with the wheel; the projection is orthographic.
 * - Strata are drawn as primitives:
 *   - sheets (codimension 1) as their incidence skeleton;
 *   - lines (codimension 2) as thick points along their incidences;
 *   - singular points (codimension 3) as large points.
 * - No WebGL2, a failed shader or a lost context falls back to the SVG frames (the caller
 *   renders them).  After a lost context the canvas stays mounted, hidden, and a restored context
 *   is used again (`onRestored`).  A software renderer (for example SwiftShader) is a WebGL2
 *   context like any other.
 * - Colours carry no theorem meaning: they are a stable palette per generator.
 */
import * as React from 'react'
import type { NScene } from './nscene'
import { buildBuffers, idToRgba, rgbaToId, pickPoint, genColour, Buffers } from './geom'

const VS = `#version 300 es
in vec3 aPos; in vec4 aCol;
uniform mat4 uMvp; uniform float uSize;
out vec4 vCol;
void main() { gl_Position = uMvp * vec4(aPos, 1.0); gl_PointSize = uSize; vCol = aCol; }`
const FS = `#version 300 es
precision mediump float;
in vec4 vCol; out vec4 o;
void main() { o = vCol; }`

type M4 = Float32Array

function mul(a: M4, b: M4): M4 {
  const o = new Float32Array(16)
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) {
    let s = 0
    for (let k = 0; k < 4; k++) s += a[k * 4 + r] * b[c * 4 + k]
    o[c * 4 + r] = s
  }
  return o
}

/** The model-view-projection matrix: centre, scale to the unit cube, rotate (yaw, pitch),
 * orthographic. `flip` draws the source (height 0) at the bottom. */
export function mvpOf(b: Buffers, yaw: number, pitch: number, zoom: number, aspect: number, flip: boolean): M4 {
  const c = [0, 1, 2].map(k => (b.min[k] + b.max[k]) / 2)
  const ext = Math.max(1, ...[0, 1, 2].map(k => b.max[k] - b.min[k]))
  const s = 1.6 / ext * zoom
  const ys = flip ? 1 : -1 // default: source at the top, time running downward
  const T = new Float32Array([s, 0, 0, 0, 0, s * ys, 0, 0, 0, 0, s, 0, -c[0] * s, -c[1] * s * ys, -c[2] * s, 1])
  const cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(pitch), sp = Math.sin(pitch)
  const Ry = new Float32Array([cy, 0, -sy, 0, 0, 1, 0, 0, sy, 0, cy, 0, 0, 0, 0, 1])
  const Rx = new Float32Array([1, 0, 0, 0, 0, cp, sp, 0, 0, -sp, cp, 0, 0, 0, 0, 1])
  const P = new Float32Array([aspect >= 1 ? 1 / aspect : 1, 0, 0, 0, 0, aspect >= 1 ? 1 : aspect, 0, 0, 0, 0, -0.5, 0, 0, 0, 0, 1])
  return mul(P, mul(Rx, mul(Ry, T)))
}

/** Screen position (CSS pixels) of point `i`. */
export function project(m: M4, b: Buffers, i: number, w: number, h: number): [number, number] {
  const x = b.pos[3 * i], y = b.pos[3 * i + 1], z = b.pos[3 * i + 2]
  const X = m[0] * x + m[4] * y + m[8] * z + m[12], Y = m[1] * x + m[5] * y + m[9] * z + m[13]
  return [(X + 1) / 2 * w, (1 - Y) / 2 * h]
}

function hexRgb(h: string): [number, number, number] {
  return [parseInt(h.slice(1, 3), 16) / 255, parseInt(h.slice(3, 5), 16) / 255, parseInt(h.slice(5, 7), 16) / 255]
}

interface GlState {
  gl: WebGL2RenderingContext; prog: WebGLProgram; vao: WebGLVertexArrayObject
  pos: WebGLBuffer; col: WebGLBuffer; pickCol: WebGLBuffer; idx: WebGLBuffer
  fbo: WebGLFramebuffer; tex: WebGLTexture; depth: WebGLRenderbuffer; w: number; h: number
}

function compile(gl: WebGL2RenderingContext): WebGLProgram | undefined {
  const sh = (t: number, src: string) => {
    const s = gl.createShader(t)!
    gl.shaderSource(s, src); gl.compileShader(s)
    return gl.getShaderParameter(s, gl.COMPILE_STATUS) ? s : undefined
  }
  const v = sh(gl.VERTEX_SHADER, VS), f = sh(gl.FRAGMENT_SHADER, FS)
  if (!v || !f) return undefined
  const p = gl.createProgram()!
  gl.attachShader(p, v); gl.attachShader(p, f); gl.linkProgram(p)
  return gl.getProgramParameter(p, gl.LINK_STATUS) ? p : undefined
}

function initGl(canvas: HTMLCanvasElement): GlState | string {
  let gl: WebGL2RenderingContext | null = null
  try { gl = canvas.getContext('webgl2', { antialias: true, preserveDrawingBuffer: true }) } catch { gl = null }
  if (!gl) return 'WebGL2 is not available'
  const prog = compile(gl)
  if (!prog) return 'the WebGL2 shaders did not compile'
  const vao = gl.createVertexArray()!
  const mk = () => gl.createBuffer()!
  const fbo = gl.createFramebuffer()!, tex = gl.createTexture()!, depth = gl.createRenderbuffer()!
  return { gl, prog, vao, pos: mk(), col: mk(), pickCol: mk(), idx: mk(), fbo, tex, depth, w: 0, h: 0 }
}

/** The index lists drawn: segments, line points (codim ≥ 2), and every pickable point. */
function primitives(b: Buffers) {
  const strong: number[] = [], pick: number[] = []
  for (let i = 0; i < b.n; i++) {
    if (b.codim[i] >= 2) strong.push(i)
    if (b.codim[i] >= 1) pick.push(i)
  }
  return { strong, pick }
}

export function Gl3D({ scene, flip, selected, onPick, onUnavailable, onRestored }: {
  scene: NScene; flip: boolean; selected?: number[]
  onPick: (i: number) => void
  /** WebGL2 cannot be used; `recoverable`: the context was lost and may be restored */
  onUnavailable: (why: string, recoverable: boolean) => void
  onRestored?: () => void
}) {
  const s = scene.slice!
  const b = React.useMemo(() => buildBuffers(s), [s])
  const ref = React.useRef<HTMLCanvasElement>(null)
  const st = React.useRef<GlState>()
  const [cam, setCam] = React.useState({ yaw: 0.6, pitch: 0.35, zoom: 1 })
  const [gen, setGen] = React.useState(0) // bumped when a lost context is restored
  const lost = React.useRef(false)
  const drag = React.useRef<{ x: number; y: number; yaw: number; pitch: number; moved: boolean }>()
  const W = 420, H = 320
  const selIdx = selected ? s.points.findIndex(p => p.occ.length === selected.length && p.occ.every((h, k) => h === selected[k])) : -1
  const prim = React.useMemo(() => primitives(b), [b])
  const m = mvpOf(b, cam.yaw, cam.pitch, cam.zoom, W / H, flip)

  React.useEffect(() => {
    const c = ref.current
    if (!c) return
    // preventDefault: the context may be restored
    const onLost = (e: Event) => { e.preventDefault(); lost.current = true; st.current = undefined; onUnavailable('the WebGL context was lost', true) }
    const onRestore = () => { lost.current = false; setGen(g => g + 1); onRestored?.() }
    c.addEventListener('webglcontextlost', onLost)
    c.addEventListener('webglcontextrestored', onRestore)
    return () => { c.removeEventListener('webglcontextlost', onLost); c.removeEventListener('webglcontextrestored', onRestore) }
  }, [])

  React.useEffect(() => {
    const c = ref.current
    if (!c || lost.current) return
    if (!st.current) {
      const r = initGl(c)
      if (typeof r === 'string') { onUnavailable(r, false); return }
      st.current = r
    }
    const g = st.current
    const gl = g.gl
    const dpr = 1
    c.width = W * dpr; c.height = H * dpr
    // vertex data
    const pos = new Float32Array(b.pos)
    const col = new Float32Array(4 * b.n), pcol = new Float32Array(4 * b.n)
    for (let i = 0; i < b.n; i++) {
      const [r, gg, bb] = hexRgb(genColour(b.gen[i]))
      col.set([r, gg, bb, b.codim[i] === 1 ? 0.55 : 1], 4 * i)
      const [pr, pg, pb, pa] = idToRgba(b.ids[i])
      pcol.set([pr / 255, pg / 255, pb / 255, pa / 255], 4 * i)
    }
    gl.useProgram(g.prog)
    gl.bindVertexArray(g.vao)
    gl.bindBuffer(gl.ARRAY_BUFFER, g.pos); gl.bufferData(gl.ARRAY_BUFFER, pos, gl.STATIC_DRAW)
    gl.bindBuffer(gl.ARRAY_BUFFER, g.col); gl.bufferData(gl.ARRAY_BUFFER, col, gl.STATIC_DRAW)
    gl.bindBuffer(gl.ARRAY_BUFFER, g.pickCol); gl.bufferData(gl.ARRAY_BUFFER, pcol, gl.STATIC_DRAW)
    const aPos = gl.getAttribLocation(g.prog, 'aPos'), aCol = gl.getAttribLocation(g.prog, 'aCol')
    gl.bindBuffer(gl.ARRAY_BUFFER, g.pos); gl.enableVertexAttribArray(aPos); gl.vertexAttribPointer(aPos, 3, gl.FLOAT, false, 0, 0)
    // pick framebuffer
    gl.bindTexture(gl.TEXTURE_2D, g.tex)
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, c.width, c.height, 0, gl.RGBA, gl.UNSIGNED_BYTE, null)
    gl.bindRenderbuffer(gl.RENDERBUFFER, g.depth)
    gl.renderbufferStorage(gl.RENDERBUFFER, gl.DEPTH_COMPONENT16, c.width, c.height)
    gl.bindFramebuffer(gl.FRAMEBUFFER, g.fbo)
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, g.tex, 0)
    gl.framebufferRenderbuffer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.RENDERBUFFER, g.depth)
    gl.bindFramebuffer(gl.FRAMEBUFFER, null)
    g.w = c.width; g.h = c.height
    const uMvp = gl.getUniformLocation(g.prog, 'uMvp'), uSize = gl.getUniformLocation(g.prog, 'uSize')
    const draw = (pickPass: boolean) => {
      gl.bindFramebuffer(gl.FRAMEBUFFER, pickPass ? g.fbo : null)
      gl.viewport(0, 0, c.width, c.height)
      gl.clearColor(0, 0, 0, 0)
      gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT)
      gl.enable(gl.DEPTH_TEST)
      if (pickPass) gl.disable(gl.BLEND)
      else { gl.enable(gl.BLEND); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA) }
      gl.uniformMatrix4fv(uMvp, false, m)
      gl.bindBuffer(gl.ARRAY_BUFFER, pickPass ? g.pickCol : g.col)
      gl.enableVertexAttribArray(aCol); gl.vertexAttribPointer(aCol, 4, gl.FLOAT, false, 0, 0)
      const drawIdx = (mode: number, idx: number[] | Uint32Array, size: number) => {
        if (!idx.length) return
        gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, g.idx)
        gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, idx instanceof Uint32Array ? idx : Uint32Array.from(idx), gl.DYNAMIC_DRAW)
        gl.uniform1f(uSize, size)
        gl.drawElements(mode, idx.length, gl.UNSIGNED_INT, 0)
      }
      if (!pickPass) {
        drawIdx(gl.LINES, b.lines, 1)
      }
      drawIdx(gl.POINTS, prim.pick, pickPass ? 9 : 4)
      drawIdx(gl.POINTS, prim.strong, pickPass ? 13 : 9)
      if (!pickPass && selIdx >= 0) { gl.disable(gl.DEPTH_TEST); drawIdx(gl.POINTS, [selIdx], 15) }
    }
    draw(true)
    draw(false)
  }, [b, m[0], m[1], m[2], m[5], m[6], m[9], m[10], selIdx, gen])

  const readPick = (cx: number, cy: number): number | undefined => {
    const g = st.current
    if (!g) return undefined
    const gl = g.gl
    const R = 3, px = Math.round(cx), py = g.h - 1 - Math.round(cy)
    const buf = new Uint8Array(4 * (2 * R + 1) * (2 * R + 1))
    gl.bindFramebuffer(gl.FRAMEBUFFER, g.fbo)
    gl.readPixels(px - R, py - R, 2 * R + 1, 2 * R + 1, gl.RGBA, gl.UNSIGNED_BYTE, buf)
    gl.bindFramebuffer(gl.FRAMEBUFFER, null)
    // the nearest non-background id to the centre
    let best: number | undefined, bestD = Infinity
    for (let y = 0; y <= 2 * R; y++) for (let x = 0; x <= 2 * R; x++) {
      const o = 4 * (y * (2 * R + 1) + x)
      if (buf[o + 3] === 0) continue
      const id = rgbaToId(buf[o], buf[o + 1], buf[o + 2])
      const d = (x - R) ** 2 + (y - R) ** 2
      if (pickPoint(b, id) !== undefined && d < bestD) { bestD = d; best = pickPoint(b, id) }
    }
    return best
  }

  // screen positions of the singular strata, for tests and screen readers
  const screen = prim.strong.map(i => { const [x, y] = project(m, b, i, W, H); return { occ: s.points[i].occ.join('.'), x: +x.toFixed(1), y: +y.toFixed(1) } })
  return (
    <div>
      <canvas ref={ref} data-testid="gl-canvas" data-screen={JSON.stringify(screen)}
        width={W} height={H} style={{ width: W, height: H, border: '1px solid rgba(128,128,128,0.35)', cursor: 'crosshair', touchAction: 'none' }}
        aria-label={`3D view of a 3-dimensional slice with ${prim.strong.length} singular strata; click to select`}
        onPointerDown={e => { drag.current = { x: e.clientX, y: e.clientY, yaw: cam.yaw, pitch: cam.pitch, moved: false } }}
        onPointerMove={e => {
          const d = drag.current
          if (!d || e.buttons === 0) return
          const dx = e.clientX - d.x, dy = e.clientY - d.y
          if (Math.abs(dx) + Math.abs(dy) > 3) d.moved = true
          if (d.moved) setCam(c => ({ ...c, yaw: d.yaw + dx * 0.01, pitch: Math.max(-1.5, Math.min(1.5, d.pitch + dy * 0.01)) }))
        }}
        onPointerUp={e => {
          const d = drag.current
          drag.current = undefined
          if (d?.moved) return
          const r = (e.target as HTMLCanvasElement).getBoundingClientRect()
          const i = readPick(e.clientX - r.left, e.clientY - r.top)
          if (i !== undefined) onPick(i)
        }}
        onWheel={e => { e.preventDefault(); setCam(c => ({ ...c, zoom: Math.max(0.3, Math.min(5, c.zoom * (e.deltaY < 0 ? 1.1 : 1 / 1.1))) })) }} />
      <div style={{ fontSize: 11, opacity: 0.7 }}>drag to orbit, wheel to zoom; sheets are drawn as their incidence skeleton</div>
    </div>)
}
