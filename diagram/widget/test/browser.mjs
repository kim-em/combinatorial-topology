// U0 browser harness: the *real* Lean InfoView (@leanprover/infoview, as shipped to VS Code) in
// headless Chromium, connected to a real `lake serve`.  The harness plays the editor: it owns the
// document text, forwards LSP traffic, applies `WorkspaceEdit`s (refusing version mismatches as
// VS Code does) and moves the cursor on `showDocument`.  The test then *clicks* the SVG diagram
// and the candidate buttons and checks the resulting source against the replay files.
//
//   node test/browser.mjs     (needs a Chromium; set CHROME=/path/to/chrome or have the
//                              Playwright cache in ~/.cache/ms-playwright)
import { readFileSync, existsSync, mkdirSync, readdirSync } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { dirname, join } from 'node:path'
import { homedir } from 'node:os'
import assert from 'node:assert/strict'
import { chromium } from 'playwright-core'
import { LeanServer, applyEdits, positionOf } from './lsp.mjs'

const here = dirname(fileURLToPath(import.meta.url))
const pkg = join(here, '..', '..')
const outDir = join(here, 'out')
mkdirSync(outDir, { recursive: true })
// INFOVIEW_DIST=/path/to/@leanprover/infoview/dist tests another InfoView release
const infoviewDist = process.env.INFOVIEW_DIST ?? join(here, '..', 'node_modules', '@leanprover', 'infoview', 'dist')
const log = (...a) => console.log('  ', ...a)

function findChrome() {
  if (process.env.CHROME) return process.env.CHROME
  const base = join(homedir(), '.cache', 'ms-playwright')
  for (const d of existsSync(base) ? readdirSync(base).sort().reverse() : []) {
    for (const rel of ['chrome-headless-shell-linux64/chrome-headless-shell', 'chrome-linux/chrome', 'chrome-linux64/chrome']) {
      const p = join(base, d, rel)
      if (existsSync(p)) return p
    }
  }
  throw new Error('no Chromium found; set CHROME')
}

const HTML = `<!doctype html><html><head><meta charset="utf-8">
<style>body{font-family:sans-serif;font-size:13px;background:#fff;color:#222;width:900px}</style>
<link rel="stylesheet" href="http://harness.local/infoview/index.css"></head>
<body><div id="root"></div>
<script type="module">
import { loadRenderInfoview } from 'http://harness.local/infoview/loader.production.min.js'
const d = 'http://harness.local/infoview/'
const imports = {
  '@leanprover/infoview': d + 'index.production.min.js',
  'react': d + 'react.production.min.js',
  'react/jsx-runtime': d + 'react-jsx-runtime.production.min.js',
  'react-dom': d + 'react-dom.production.min.js',
}
const editorApi = {
  saveConfig: async () => {},
  sendClientRequest: (uri, method, params) => window.__request(uri, method, params),
  sendClientNotification: (uri, method, params) => window.__notify(uri, method, params),
  subscribeServerNotifications: m => window.__subscribe(m),
  unsubscribeServerNotifications: async () => {},
  subscribeClientNotifications: m => window.__subscribeClient(m),
  unsubscribeClientNotifications: async () => {},
  copyToClipboard: t => window.__copy(t),
  insertText: async () => {},
  applyEdit: te => window.__applyEdit(te),
  showDocument: s => window.__showDocument(s),
  restartFile: async () => {},
  createRpcSession: uri => window.__createRpcSession(uri),
  closeRpcSession: async () => {},
}
loadRenderInfoview(imports, [editorApi, document.getElementById('root')], api => {
  window.infoviewApi = api
  window.__ready()
})
</script></body></html>`

class Editor {
  constructor(lean, page) {
    this.lean = lean; this.page = page
    this.docs = new Map(); this.serverSubs = new Set(); this.clientSubs = new Set()
    this.edits = []; this.copied = []
    lean.onNotification(msg => {
      if (this.serverSubs.has(msg.method))
        page.evaluate(([m, p]) => window.infoviewApi?.gotServerNotification(m, p), [msg.method, msg.params]).catch(() => {})
    })
  }
  async install() {
    const p = this.page
    await p.exposeFunction('__request', async (uri, method, params) => this.lean.request(method, params))
    await p.exposeFunction('__notify', async (uri, method, params) => this.lean.notify(method, params))
    await p.exposeFunction('__subscribe', async m => { this.serverSubs.add(m) })
    await p.exposeFunction('__subscribeClient', async m => { this.clientSubs.add(m) })
    await p.exposeFunction('__copy', async t => { this.copied.push(t) })
    await p.exposeFunction('__createRpcSession', async uri => this.lean.rpcConnect(uri))
    await p.exposeFunction('__applyEdit', async we => this.applyWorkspaceEdit(we))
    await p.exposeFunction('__showDocument', async s => { await this.setCursor(s.uri, s.selection.start) })
  }
  async applyWorkspaceEdit(we) {
    for (const te of we.documentChanges ?? []) {
      const d = this.docs.get(te.textDocument.uri)
      if (!d) throw new Error('unknown document')
      // VS Code refuses a versioned edit for another document version
      if (te.textDocument.version !== null && te.textDocument.version !== d.version)
        throw new Error(`version mismatch: edit for ${te.textDocument.version}, document at ${d.version}`)
      this.edits.push(te)
      await this.setText(te.textDocument.uri, applyEdits(d.text, te.edits), false)
    }
  }
  async open(file) {
    const uri = pathToFileURL(file).href
    const d = { uri, text: readFileSync(file, 'utf8'), version: 1 }
    this.docs.set(uri, d)
    await this.lean.open(uri, d.text, 1)
    await this.clientNote('textDocument/didOpen', { textDocument: { uri, languageId: 'lean4', version: 1, text: d.text } })
    return d
  }
  async clientNote(method, params) {
    if (this.clientSubs.has(method))
      await this.page.evaluate(([m, p]) => window.infoviewApi.sentClientNotification(m, p), [method, params])
  }
  /** Replace the text (as typing or an applied edit would) and notify server and InfoView. */
  async setText(uri, text, wait = true) {
    const d = this.docs.get(uri)
    d.text = text; d.version++
    const params = { textDocument: { uri, version: d.version }, contentChanges: [{ text }] }
    this.lean.notify('textDocument/didChange', params)
    await this.clientNote('textDocument/didChange', params)
    if (wait) await this.settle(uri)
  }
  async settle(uri) {
    const d = this.docs.get(uri)
    await this.lean.request('textDocument/waitForDiagnostics', { uri, version: d.version })
  }
  async setCursor(uri, position) {
    this.cursor = { uri, range: { start: position, end: position } }
    await this.page.evaluate(loc => window.infoviewApi.changedCursorLocation(loc), this.cursor)
  }
}

async function main() {
  const lean = new LeanServer(pkg, { log: process.env.LSP_LOG === '1' })
  const initResult = await lean.initialize(pathToFileURL(pkg).href)
  const browser = await chromium.launch({ executablePath: findChrome(), headless: true })
  const consoleErrors = []
  try {
    const page = await browser.newPage({ viewport: { width: 960, height: 1400 } })
    page.on('console', m => { if (m.type() === 'error') consoleErrors.push(m.text()) })
    page.on('pageerror', e => consoleErrors.push(String(e)))
    // Serve the harness page and the InfoView distribution; block every other request.
    await page.route('**/*', async route => {
      const url = new URL(route.request().url())
      if (url.host !== 'harness.local') return route.abort()
      if (url.pathname === '/') return route.fulfill({ contentType: 'text/html', body: HTML })
      const f = join(infoviewDist, url.pathname.replace(/^\/infoview\//, ''))
      if (!existsSync(f)) return route.fulfill({ status: 404, body: '' })
      const ct = f.endsWith('.js') ? 'text/javascript' : f.endsWith('.css') ? 'text/css' : 'application/octet-stream'
      return route.fulfill({ contentType: ct, body: readFileSync(f) })
    })
    const ed = new Editor(lean, page)
    await ed.install()
    let readyResolve
    const ready = new Promise(r => { readyResolve = r })
    await page.exposeFunction('__ready', async () => readyResolve())
    await page.goto('http://harness.local/')
    await ready

    const show = async (d, needle) => {
      const pos = positionOf(d.text, needle); pos.character += 1
      await ed.setCursor(d.uri, pos)
    }
    const startDoc = async file => {
      const d = await ed.open(file)
      await show(d, 'diagram?')
      return d
    }

    const panel = page.locator('[data-testid=diagram-panel]').first()
    const node = (side, k) => panel.locator(`svg[data-side=${side}] g.diagram-node[data-layer="${k}"]`)
    const accept = async (d, tactic) => {
      const btn = panel.locator(`button[data-tactic="${tactic}"]`)
      await btn.waitFor({ timeout: 120000 })
      const v = d.version
      await btn.click()
      await waitFor(() => d.version > v, `edit for ${tactic}`)
      await ed.settle(d.uri)
      log(`✓ clicked → ${tactic}`)
    }
    const select = async (side, i, j) => {
      await node(side, i).waitFor({ timeout: 120000 })
      await node(side, i).click()
      if (j !== i) await node(side, j).click({ modifiers: ['Shift'] })
      await waitForText(panel, `Selected ${side} layers ${i}..${j}`).catch(async e => {
        await page.screenshot({ path: join(outDir, 'failure.png'), fullPage: true })
        console.error('panel text:', await panel.textContent())
        throw e
      })
    }

    // ---- R3 ----
    console.log('R3 in the real InfoView')
    const r3 = await ed.open(join(here, 'fixtures', 'R3.lean'))
    // InfoView start-up sequence (as in vscode-lean4): initialize, server info, cursor
    const p0 = positionOf(r3.text, 'diagram?'); p0.character += 1
    const loc0 = { uri: r3.uri, range: { start: p0, end: p0 } }
    await page.evaluate(loc => window.infoviewApi.initialize(loc), loc0)
    await page.evaluate(r => window.infoviewApi.serverRestarted(r), initResult)
    await ed.setCursor(r3.uri, p0)
    await node('lhs', 5).waitFor({ timeout: 180000 })
    const labels = await panel.locator('svg[data-side=lhs] g.diagram-node text').allTextContents()
    assert.deepEqual(labels, ['Δ', 'f', '𝒮', 'f', 'μ'])
    log('✓ panel rendered the SVG scene:', labels.join(' '))
    await page.screenshot({ path: join(outDir, 'r3-initial.png'), fullPage: true })
    await select('lhs', 3, 3)
    await page.screenshot({ path: join(outDir, 'r3-selected.png'), fullPage: true })
    await accept(r3, 'diagram_exchange lhs at 3')
    // the cursor followed the marker, the panel shows the new goal
    await waitForText(panel, 'f ▷ A ≫ B ◁ f ≫ 𝒮 ▷ B')
    log('✓ panel moved on to the new goal')
    const beforeStep2 = r3.text
    await select('lhs', 1, 3)
    await accept(r3, 'diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3')
    await panel.locator('[data-testid=undo]').click()
    await waitFor(() => r3.text === beforeStep2, 'undo')
    await ed.settle(r3.uri)
    log('✓ "Undo last step" restored the text')
    await show(r3, 'diagram?')
    await select('lhs', 1, 3)
    await accept(r3, 'diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3')
    await select('lhs', 2, 4)
    await accept(r3, 'diagram_rw lhs [HopfObj.antipode_left B] at 2 4')
    // stale document: the user types while the panel still shows the old scene
    await select('lhs', 1, 2)
    await panel.locator('button[data-tactic="diagram_rw lhs [IsComonHom.hom_counit f] at 1 2"]').waitFor({ timeout: 120000 })
    const typed = r3.text.replace('namespace Diagram', '-- typing\nnamespace Diagram')
    await ed.setText(r3.uri, typed, false)
    const nEdits = ed.edits.length
    await panel.locator('button[data-tactic="diagram_rw lhs [IsComonHom.hom_counit f] at 1 2"]').click()
    await waitForText(panel, 'refused')
    assert.equal(ed.edits.length, nEdits, 'no edit was applied')
    assert.equal(r3.text, typed, 'the source is unchanged')
    log('✓ stale scene refused:', (await panel.locator('[data-testid=status]').textContent()).slice(0, 110))
    await ed.setText(r3.uri, typed.replace('-- typing\n', ''))
    await show(r3, 'diagram?')
    await select('lhs', 1, 2)
    await accept(r3, 'diagram_rw lhs [IsComonHom.hom_counit f] at 1 2')
    await select('lhs', 1, 1)
    await accept(r3, 'diagram_close')
    await page.screenshot({ path: join(outDir, 'r3-closed.png'), fullPage: true })
    assert.deepEqual(lean.errors(r3.uri), [])
    const replay = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayR3.lean'), 'utf8')
    const body = r3.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')
    assert.ok(replay.endsWith(body), 'clicking produced exactly Tests/Widget/ReplayR3.lean')
    log('✓ clicking produced exactly Tests/Widget/ReplayR3.lean')

    // ---- R4 and R1: rendering ----
    console.log('R4 / R1 rendering in the real InfoView')
    const r4 = await startDoc(join(here, 'fixtures', 'R4.lean'))
    await node('rhs', 5).waitFor({ timeout: 180000 })
    const dStrands = await panel.locator('svg[data-side=rhs] path[stroke="#7f7f7f"]').count()
    assert.ok(dStrands > 0, 'the action strand is drawn')
    log(`✓ R4 action scene rendered (${dStrands} D-strand segments)`)
    await page.screenshot({ path: join(outDir, 'r4-initial.png'), fullPage: true })
    await select('rhs', 3, 3)
    await accept(r4, 'action_exchange rhs at 3')
    await page.screenshot({ path: join(outDir, 'r4-step1.png'), fullPage: true })
    const r1 = await startDoc(join(here, 'fixtures', 'R1.lean'))
    await show(r1, 'diagram? -- step 3')
    await node('rhs', 2).waitFor({ timeout: 180000 })
    await page.screenshot({ path: join(outDir, 'r1-step3.png'), fullPage: true })
    log('✓ R1 intermediate goal rendered')

    const hookErrors = consoleErrors.filter(e => /hook|Invalid|Minified React/i.test(e))
    assert.deepEqual(hookErrors, [], 'no React hook errors (single React copy)')
    log(`✓ no React errors in the page console (${consoleErrors.length} other console errors)`)
    for (const e of consoleErrors) log('  console:', e.slice(0, 160))
    console.log(`browser harness: all checks passed; screenshots in ${outDir}`)
  } finally {
    await browser.close()
    await lean.shutdown()
  }
}

async function waitFor(pred, what, timeout = 120000) {
  const t0 = Date.now()
  while (!pred()) {
    if (Date.now() - t0 > timeout) throw new Error(`timeout waiting for ${what}`)
    await new Promise(r => setTimeout(r, 50))
  }
}
async function waitForText(loc, text, timeout = 120000) {
  const t0 = Date.now()
  while (!((await loc.textContent()) ?? '').includes(text)) {
    if (Date.now() - t0 > timeout) throw new Error(`timeout waiting for text '${text}'`)
    await new Promise(r => setTimeout(r, 100))
  }
}

main().catch(e => { console.error('FAILED:', e); process.exitCode = 1 })
