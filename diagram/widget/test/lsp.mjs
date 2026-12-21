// Minimal LSP client for `lake serve`, used by the U0 test harnesses.
import { spawn } from 'node:child_process'

export class LeanServer {
  constructor(cwd, { log = false } = {}) {
    this.proc = spawn('lake', ['serve'], { cwd, stdio: ['pipe', 'pipe', 'pipe'] })
    this.nextId = 1
    this.pending = new Map()
    this.handlers = []
    this.buf = Buffer.alloc(0)
    this.log = log
    this.diagnostics = new Map()
    this.proc.stdout.on('data', d => this.onData(d))
    this.proc.stdin.on('error', () => {})
    this.proc.stderr.on('data', d => { if (this.log) process.stderr.write(`[lean] ${d}`) })
    this.proc.on('exit', code => {
      for (const [, p] of this.pending) p.reject(new Error(`lake serve exited (${code})`))
    })
    this.onNotification(msg => {
      if (msg.method === 'textDocument/publishDiagnostics')
        this.diagnostics.set(msg.params.uri, msg.params.diagnostics)
    })
  }
  onData(d) {
    this.buf = Buffer.concat([this.buf, d])
    for (;;) {
      const sep = this.buf.indexOf('\r\n\r\n')
      if (sep < 0) return
      const header = this.buf.subarray(0, sep).toString()
      const m = /Content-Length: (\d+)/i.exec(header)
      const len = Number(m[1])
      if (this.buf.length < sep + 4 + len) return
      const body = this.buf.subarray(sep + 4, sep + 4 + len).toString('utf8')
      this.buf = this.buf.subarray(sep + 4 + len)
      const msg = JSON.parse(body)
      if (this.log) console.error('<=', body.slice(0, 300))
      if (msg.id !== undefined && msg.method === undefined) {
        const p = this.pending.get(msg.id)
        if (p) {
          this.pending.delete(msg.id)
          if (msg.error) p.reject(Object.assign(new Error(msg.error.message), { code: msg.error.code, data: msg.error.data }))
          else p.resolve(msg.result)
        }
      } else if (msg.id !== undefined) {
        // server -> client request: answer with null
        this.send({ jsonrpc: '2.0', id: msg.id, result: null })
      } else {
        for (const h of this.handlers) h(msg)
      }
    }
  }
  send(msg) {
    if (this.closed && msg.method !== 'shutdown' && msg.method !== 'exit') return
    const body = JSON.stringify(msg)
    if (this.log) console.error('=>', body.slice(0, 300))
    const b = Buffer.from(body, 'utf8')
    this.proc.stdin.write(`Content-Length: ${b.length}\r\n\r\n`)
    this.proc.stdin.write(b)
  }
  request(method, params) {
    const id = this.nextId++
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject })
      this.send({ jsonrpc: '2.0', id, method, params })
    })
  }
  notify(method, params) { this.send({ jsonrpc: '2.0', method, params }) }
  onNotification(h) { this.handlers.push(h) }

  async initialize(rootUri) {
    const r = await this.request('initialize', {
      processId: process.pid, rootUri, capabilities: {
        textDocument: { publishDiagnostics: {} }, window: { showDocument: { support: true } },
      },
    })
    this.notify('initialized', {})
    return r
  }
  async open(uri, text, version = 1) {
    this.notify('textDocument/didOpen', {
      textDocument: { uri, languageId: 'lean4', version, text }, dependencyBuildMode: 'once',
    })
    await this.request('textDocument/waitForDiagnostics', { uri, version })
  }
  async change(uri, version, text) {
    this.notify('textDocument/didChange', {
      textDocument: { uri, version }, contentChanges: [{ text }],
    })
    await this.request('textDocument/waitForDiagnostics', { uri, version })
  }
  async rpcConnect(uri) {
    const r = await this.request('$/lean/rpc/connect', { uri })
    const sessionId = String(r.sessionId)
    const t = setInterval(() => this.notify('$/lean/rpc/keepAlive', { uri, sessionId }), 2000)
    t.unref()
    ;(this.timers ??= []).push(t)
    return sessionId
  }
  rpcCall(uri, sessionId, position, method, params) {
    return this.request('$/lean/rpc/call', { textDocument: { uri }, position, sessionId, method, params })
  }
  errors(uri) { return (this.diagnostics.get(uri) ?? []).filter(d => d.severity === 1) }
  async shutdown() {
    for (const t of this.timers ?? []) clearInterval(t)
    this.closed = true
    try { await Promise.race([this.request('shutdown', null), new Promise(r => setTimeout(r, 3000))]) } catch {}
    this.notify('exit', null)
    setTimeout(() => this.proc.kill('SIGKILL'), 2000).unref()
  }
}

/** Apply a (non-overlapping) list of LSP edits to `text`; columns are UTF-16 code units. */
export function applyEdits(text, edits) {
  const lines = text.split('\n')
  const offset = p => {
    let o = 0
    for (let l = 0; l < p.line; l++) o += lines[l].length + 1
    // JS strings are UTF-16, so LSP columns are JS string indices
    if (p.line >= lines.length || p.character > lines[p.line].length) throw new Error(`bad position ${JSON.stringify(p)}`)
    return o + p.character
  }
  const sorted = [...edits].sort((a, b) => offset(b.range.start) - offset(a.range.start))
  for (const e of sorted) text = text.slice(0, offset(e.range.start)) + e.newText + text.slice(offset(e.range.end))
  return text
}

/** UTF-16 position of the first occurrence of `needle`. */
export function positionOf(text, needle) {
  const i = text.indexOf(needle)
  if (i < 0) throw new Error(`'${needle}' not found`)
  const before = text.slice(0, i).split('\n')
  return { line: before.length - 1, character: before[before.length - 1].length }
}
