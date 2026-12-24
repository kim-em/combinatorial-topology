// U0 browser harness: the *real* Lean InfoView (@leanprover/infoview, as shipped to VS Code) in
// headless Chromium, connected to a real `lake serve`.  The harness plays the editor: it owns the
// document text, forwards LSP traffic, applies `WorkspaceEdit`s (refusing version mismatches as
// VS Code does) and moves the cursor on `showDocument`.  The test then *clicks* the SVG diagram
// and the candidate buttons and checks the resulting source against the replay files.
//
//   node test/browser.mjs     (needs a Chromium; set CHROME=/path/to/chrome or have the
//                              Playwright cache in ~/.cache/ms-playwright)
//   THROTTLE=6 node test/browser.mjs   (the page CPU slowed 6-fold, as on a slow CI runner)
import { readFileSync, writeFileSync, existsSync, mkdirSync, readdirSync, chmodSync, accessSync, constants as fsc } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { dirname, join } from 'node:path'
import { homedir } from 'node:os'
import { isDeepStrictEqual } from 'node:util'
import assert from 'node:assert/strict'
import { chromium } from 'playwright-core'
import { LeanServer, applyEdits, positionOf } from './lsp.mjs'
import { readingCopy, READ_R1, READ_R3 } from './reading.mjs'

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
    await p.exposeFunction('__request', async (uri, method, params) => {
      const r = this.lean.request(method, params)
      // a test can hold the answers of edit requests, as a slow server would: the request then
      // stays in flight until `release()`, whatever the speed of the machine
      if (this.held && method === '$/lean/rpc/call' && /\.rpcPrepare(Edit|Undo)$/.test(params?.method ?? '')) {
        const gate = this.held
        try { await r } catch {}
        await gate
      }
      return r
    })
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
      // VS Code refuses an edit of a read-only file
      try { accessSync(fileURLToPath(te.textDocument.uri), fsc.W_OK) } catch { throw new Error('Cannot edit in read-only editor.') }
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
  const consoleErrors = [], consoleDebug = []
  try {
    const page = await browser.newPage({ viewport: { width: 960, height: 1400 } })
    page.on('console', m => {
      if (m.type() === 'error') consoleErrors.push(m.text())
      if (m.type() === 'debug') consoleDebug.push(m.text())
    })
    page.on('pageerror', e => consoleErrors.push(String(e)))
    // THROTTLE=N slows the page's CPU N-fold (Chromium's DevTools throttling), as on a slow CI
    // runner: the timing assumptions of the harness are checked with it (e.g. THROTTLE=6)
    const throttle = Number(process.env.THROTTLE ?? 1)
    if (throttle > 1) {
      const cdp = await page.context().newCDPSession(page)
      await cdp.send('Emulation.setCPUThrottlingRate', { rate: throttle })
      log(`page CPU throttled ${throttle}x`)
    }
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
    const nodeIn = (view, k) => panel.locator(`svg[data-view=${view}] g.diagram-node[data-layer="${k}"]`)
    /** Click the Insert button of the candidate `tactic` (with `attr = 'block'`: of block step `tactic`). */
    const accept = async (d, tactic, attr = 'tactic') => {
      const btn = panel.locator(`button[data-${attr}="${tactic}"]`)
      await btn.waitFor({ timeout: 120000 })
      const v = d.version
      const fps = async () => (await panel.locator('.diagram-goal').evaluateAll(es => es.map(e => e.dataset.fingerprint))).join(',')
      const fp0 = await fps()
      await btn.click()
      await waitFor(() => d.version > v, `edit for ${tactic}`)
      await ed.settle(d.uri)
      // wait for the panel to show the new goal (so the next click is not reset by a late reload)
      const t0 = Date.now()
      while (Date.now() - t0 < 60000 && (await fps().catch(() => '')) === fp0) await new Promise(r => setTimeout(r, 100))
      log(`✓ clicked → ${tactic}`)
    }
    /** Accept the candidate whose line satisfies `pred` (the first one, once candidates are shown). */
    const acceptWhere = async (d, pred, what) => {
      await panel.locator('ul.diagram-candidates button[data-tactic]').first().waitFor({ timeout: 120000 })
      const ts = await panel.locator('ul.diagram-candidates button[data-tactic]').evaluateAll(bs => bs.map(b => b.dataset.tactic))
      const t = ts.find(pred)
      assert.ok(t, `${what}: no such candidate among ${JSON.stringify(ts)}`)
      await accept(d, t)
      return t
    }
    const pickStrand = async (side, k, pos) => {
      await panel.locator(`svg[data-side=${side}] circle.diagram-point[data-boundary="${k}"][data-pos="${pos}"]`).click()
      await waitForText(panel, `Selected ${side} strand ${pos} below layer ${k}`)
    }
    const selectSet = async (side, ks) => {
      await node(side, ks[0]).waitFor({ timeout: 120000 })
      await node(side, ks[0]).click()
      for (const k of ks.slice(1)) await node(side, k).click({ modifiers: ['Control'] })
      await waitForText(panel, `Selected ${side} layers {${ks.join(', ')}}`)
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
    const status = await panel.locator('[data-testid=status]').textContent()
    assert.ok(status.includes('[edit/stale-version]') && status.includes('being refreshed'), status)
    log('✓ stale scene refused:', status.slice(0, 110))
    await ed.setText(r3.uri, typed.replace('-- typing\n', ''))
    await show(r3, 'diagram?')
    await select('lhs', 1, 2)
    // typing after the proof while the panel shows the move: the click is refused, the panel takes
    // a new view by itself (a new token, the selection kept), and the next click inserts the move
    const hom = 'button[data-tactic="diagram_rw lhs [IsComonHom.hom_counit f] at 1 2"]'
    await panel.locator(hom).waitFor({ timeout: 120000 })
    const token0 = await panel.getAttribute('data-snapshot')
    const noted = r3.text + '-- a note\n'
    const nNoted = ed.edits.length
    const statusOf = async () => (await panel.locator('[data-testid=status]').textContent()) ?? ''
    const before = await statusOf()
    await ed.setText(r3.uri, noted, false)
    await panel.locator(hom).click()
    for (const t0 = Date.now(); ; await new Promise(r => setTimeout(r, 100))) {
      const st = await statusOf()
      if (st !== before && st.includes('being refreshed')) break
      if (Date.now() - t0 > 120000) throw new Error(`timeout waiting for the refusal; status: ${st}`)
    }
    assert.equal(ed.edits.length, nNoted, 'no edit was applied')
    assert.equal(r3.text, noted, 'the source is as typed')
    await ed.settle(r3.uri)
    for (const t0 = Date.now(); ; await new Promise(r => setTimeout(r, 100))) {
      const t = await panel.getAttribute('data-snapshot')
      if (t && t !== token0) break
      if (Date.now() - t0 > 120000) throw new Error('timeout waiting for a new view after the refusal')
    }
    log('✓ refused while typing after the proof; the panel took a new view without editing the source')
    await accept(r3, 'diagram_rw lhs [IsComonHom.hom_counit f] at 1 2')
    assert.ok(r3.text.endsWith('-- a note\n'), 'the typed note is kept')
    await ed.setText(r3.uri, r3.text.slice(0, -'-- a note\n'.length))
    await show(r3, 'diagram?')
    await select('lhs', 1, 1)
    await accept(r3, 'diagram_close')
    await page.screenshot({ path: join(outDir, 'r3-closed.png'), fullPage: true })
    assert.deepEqual(lean.errors(r3.uri), [])
    const replay = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayR3.lean'), 'utf8')
    const body = r3.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')
    assert.ok(replay.endsWith(body), 'clicking produced exactly Tests/Widget/ReplayR3.lean')
    log('✓ clicking produced exactly Tests/Widget/ReplayR3.lean')

    // ---- R3 by named patterns: ctrl-click a non-contiguous selection ----
    console.log('R3 by named patterns, view controls')
    const r3p = await startDoc(join(here, 'fixtures', 'R3p.lean'))
    await node('lhs', 5).waitFor({ timeout: 180000 })
    // zoom: the SVG grows; the structure toggle shows the literal view
    const w0 = Number(await panel.locator('svg[data-side=lhs]').getAttribute('width'))
    await panel.locator('[data-testid=zoom-in]').click()
    const w1 = Number(await panel.locator('svg[data-side=lhs]').getAttribute('width'))
    assert.ok(w1 > w0 * 1.2, `zoom in: ${w0} → ${w1}`)
    await panel.locator('[data-testid=zoom-out]').click()
    log(`✓ zoom: width ${w0} → ${w1} → ${await panel.locator('svg[data-side=lhs]').getAttribute('width')}`)
    // drag a region over the first two layers (svg coordinates are page coordinates at zoom 1)
    const box1 = await node('lhs', 1).boundingBox(), box2 = await node('lhs', 2).boundingBox()
    const svgBox = await panel.locator('svg[data-side=lhs]').boundingBox()
    await page.mouse.move(svgBox.x + 2, box1.y - 4)
    await page.mouse.down()
    await page.mouse.move(svgBox.x + svgBox.width - 2, box2.y + box2.height + 2, { steps: 5 })
    await page.mouse.up()
    await waitForText(panel, 'Selected lhs layers 1..2')
    log('✓ region drag selected layers 1..2')
    // slice to the selection, then back
    await panel.locator('[data-testid=slice]').click()
    assert.equal(await panel.locator('svg[data-side=lhs] g.diagram-node').count(), 2, 'sliced view shows 2 layers')
    await page.screenshot({ path: join(outDir, 'r3p-sliced.png'), fullPage: true })
    await panel.locator('[data-testid=unslice]').click()
    assert.equal(await panel.locator('svg[data-side=lhs] g.diagram-node').count(), 5)
    log('✓ slice 1..2 and back')
    // a strand: click the point of wire 0 below layer 1
    await panel.locator('svg[data-side=lhs] circle.diagram-point[data-boundary="1"][data-pos="0"]').click()
    await waitForText(panel, 'Selected lhs strand 0 below layer 1')
    log('✓ strand picked')
    await selectSet('lhs', [1, 2, 4])
    await page.screenshot({ path: join(outDir, 'r3p-set.png'), fullPage: true })
    await accept(r3p, 'diagram_rw lhs [← IsComonHom.hom_comul f]')
    await select('lhs', 2, 4)
    await accept(r3p, 'diagram_rw lhs [HopfObj.antipode_left B]')
    await select('lhs', 1, 2)
    await accept(r3p, 'diagram_rw lhs [IsComonHom.hom_counit f]')
    await select('lhs', 1, 1)
    await accept(r3p, 'diagram_close')
    assert.deepEqual(lean.errors(r3p.uri), [])
    const replayP = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayR3p.lean'), 'utf8')
    assert.ok(replayP.endsWith(r3p.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')))
    log('✓ clicking produced exactly Tests/Widget/ReplayR3p.lean (no layer numbers)')

    // ---- the marker inside a conventional block: "Insert step" writes block steps ----
    console.log('R3 inside a conventional block (block steps)')
    const br3 = await startDoc(join(here, 'fixtures', 'BlockR3.lean'))
    await node('lhs', 5).waitFor({ timeout: 180000 })
    await selectSet('lhs', [1, 2, 4])
    await panel.locator('[data-testid=block-note]').waitFor({ timeout: 120000 })
    assert.equal(await panel.locator('ul.diagram-candidates button:not([data-block])').count(), 0,
      'inside a block every Insert button inserts a block step')
    await accept(br3, 'lhs apply ← (IsComonHom.hom_comul f)', 'block')
    await select('lhs', 2, 4)
    await accept(br3, 'lhs apply (HopfObj.antipode_left B)', 'block')
    await select('lhs', 1, 2)
    await accept(br3, 'lhs apply (IsComonHom.hom_counit f)', 'block')
    await page.screenshot({ path: join(outDir, 'block-r3.png'), fullPage: true })
    await ed.setText(br3.uri, br3.text.replace(/\n *diagram\? \[[^\n]*/, ''))
    await ed.settle(br3.uri)
    assert.deepEqual(lean.errors(br3.uri), [])
    const replayB = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayBlockR3.lean'), 'utf8')
    assert.ok(replayB.endsWith(br3.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')))
    log('✓ clicking "Insert step" produced exactly Tests/Widget/ReplayBlockR3.lean')

    // ---- R4 rebuilt from markers inside action blocks: action-mode block steps ----
    console.log('R4 as conventional blocks in action mode (block steps)')
    const br4 = await startDoc(join(here, 'fixtures', 'BlockR4.lean'))
    /** The goal is coherent: delete the first marker line, move to the next marker. */
    const nextBlock = async () => {
      await ed.setText(br4.uri, br4.text.replace(/\n *diagram\? \[[^\n]*/, ''))
      if (br4.text.includes('diagram?')) await show(br4, 'diagram?')
    }
    const selectScalar = async (k, i, j) => {
      await nodeIn(`lhs-scalar-${k}`, j).waitFor({ timeout: 120000 })
      await nodeIn(`lhs-scalar-${k}`, i).click()
      if (j !== i) await nodeIn(`lhs-scalar-${k}`, j).click({ modifiers: ['Shift'] })
      await waitForText(panel, `Selected lhs scalar ${k} layers ${i}..${j}`)
    }
    // one_smul
    await node('lhs', 3).waitFor({ timeout: 180000 })
    await select('lhs', 1, 2)
    await panel.locator('[data-testid=block-note]').waitFor({ timeout: 120000 })
    assert.equal(await panel.locator('ul.diagram-candidates button:not([data-block])').count(), 0,
      'inside an action block every Insert button inserts a block step')
    await accept(br4, 'lhs collect scalars', 'block')
    await selectScalar(1, 1, 2)
    await accept(br4, 'lhs apply (IsMonHom.one_hom f) under action', 'block')
    await select('lhs', 1, 2)
    await accept(br4, 'lhs apply (ModObj.one_smul M)', 'block')
    await nextBlock()
    // mul_smul
    await node('rhs', 5).waitFor({ timeout: 180000 })
    await select('rhs', 3, 3)
    await accept(br4, 'rhs exchange f past (A ⊴ₗ γ)', 'block')
    await select('rhs', 4, 5)
    await accept(br4, 'rhs apply (ModObj.assoc_flip M)', 'block')
    await select('lhs', 1, 2)
    await accept(br4, 'lhs collect scalars', 'block')
    await selectScalar(1, 1, 2)
    await accept(br4, 'lhs apply (IsMonHom.mul_hom f) under action', 'block')
    await selectScalar(1, 1, 1)
    await accept(br4, 'lhs exchange under action', 'block')
    await page.screenshot({ path: join(outDir, 'block-r4.png'), fullPage: true })
    await nextBlock()
    // scalarRestriction_hom, under the pending instances
    await waitForText(panel, 'A ⊴ₗ g')
    await select('rhs', 1, 1)
    await accept(br4, 'rhs exchange f past (A ⊴ₗ g)', 'block')
    await select('rhs', 2, 3)
    await accept(br4, 'rhs apply ← (IsModHom.smul_hom (A := B) (f := g))', 'block')
    await nextBlock()
    await ed.settle(br4.uri)
    assert.deepEqual(lean.errors(br4.uri), [])
    const replayB4 = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayBlockR4.lean'), 'utf8')
    assert.ok(replayB4.endsWith(br4.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')))
    log('✓ R4 rebuilt from the panel alone in action blocks: exactly Tests/Widget/ReplayBlockR4.lean')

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
    await select('rhs', 4, 5)
    await accept(r4, 'action_rw rhs [ModObj.assoc_flip M] at 4 5')
    await select('rhs', 1, 5)
    await accept(r4, 'action_collect rhs at 1 5')
    await select('lhs', 1, 2)
    await accept(r4, 'action_collect lhs at 1 2')
    // the scalar region is a nested sub-diagram: click inside it
    await nodeIn('lhs-scalar-1', 2).waitFor({ timeout: 120000 })
    await page.screenshot({ path: join(outDir, 'r4-scalar.png'), fullPage: true })
    await nodeIn('lhs-scalar-1', 1).click()
    await nodeIn('lhs-scalar-1', 2).click({ modifiers: ['Shift'] })
    await waitForText(panel, 'Selected lhs scalar 1 layers 1..2')
    await accept(r4, 'action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2')
    await nodeIn('lhs-scalar-1', 1).waitFor({ timeout: 120000 })
    await nodeIn('lhs-scalar-1', 1).click()
    await accept(r4, 'action_scalar_exchange lhs at 1 1')
    await select('lhs', 1, 1)
    await accept(r4, 'action_close')
    assert.deepEqual(lean.errors(r4.uri), [])
    const replay4 = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayR4.lean'), 'utf8')
    assert.ok(replay4.endsWith(r4.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')))
    log('✓ R4 completed by clicking, including the scalar sub-diagram: exactly Tests/Widget/ReplayR4.lean')
    const r1 = await startDoc(join(here, 'fixtures', 'R1.lean'))
    await show(r1, 'diagram? -- step 3')
    await node('rhs', 2).waitFor({ timeout: 180000 })
    await page.screenshot({ path: join(outDir, 'r1-step3.png'), fullPage: true })
    log('✓ R1 intermediate goal rendered')
    // structural visibility: associators, unitors and the unit wires
    await panel.locator('[data-testid=structural]').check()
    const lit = panel.locator('svg[data-side=lhs-structural]')
    await lit.waitFor({ timeout: 60000 })
    const dashed = await lit.locator('path[stroke-dasharray="3 3"]').count()
    const structNodes = await lit.locator('g.diagram-node[data-kind=structural]').count()
    assert.ok(dashed > 0 && structNodes > 0, `unit wires ${dashed}, structural nodes ${structNodes}`)
    // a crossing: its front strand is drawn over a background halo
    assert.ok(await lit.locator('path[stroke-width="7.2"]').count() > 0, 'crossings drawn with a gap')
    await page.screenshot({ path: join(outDir, 'r1-step3-structure.png'), fullPage: true })
    log(`✓ structure view: ${dashed} unit-wire segments, ${structNodes} structural layers, crossings`)
    // clicking a non-structural layer of the literal view selects its canonical layer
    await lit.locator('g.diagram-node[data-kind=atom]').first().click()
    await waitForText(panel, 'Selected lhs layers 1..1')
    await panel.locator('[data-testid=structural]').uncheck()

    // clicking a structural layer of the literal view selects the cut of the canonical diagram
    // it sits in (where `diagram_insert` acts)
    await panel.locator('[data-testid=structural]').check()
    const cutNode = lit.locator('g.diagram-node[data-kind=structural]:not([data-cut=""])').first()
    await cutNode.click()
    await waitForText(panel, 'Selected lhs strand')
    log(`✓ structural layer (cut ${await cutNode.getAttribute('data-cut')}) selects a cut: ${(await panel.locator('.diagram-selection').textContent()).split(' (')[0]}`)
    await panel.locator('[data-testid=structural]').uncheck()

    // ---- bicategories: regions, structure, non-contiguous selection, strand picker ----
    console.log('Bicategory goal')
    const bc = await startDoc(join(here, 'fixtures', 'Bicat.lean'))
    await node('lhs', 4).waitFor({ timeout: 180000 })
    const regions = await panel.locator('svg[data-side=lhs] text.diagram-region').allTextContents()
    assert.ok(regions.includes('a') && regions.includes('b'), `region labels ${regions}`)
    await page.screenshot({ path: join(outDir, 'bicat.png'), fullPage: true })
    log(`✓ objects drawn between the wires: ${regions.length} region labels (${[...new Set(regions)].join(', ')})`)
    // the strand picker: zoomed out, the two input strands of layer 2 (`c`) meet just above it;
    // repeated clicks at one spot cycle through the strands there
    for (let k = 0; k < 4; k++) await panel.locator('[data-testid=zoom-out]').click()
    await waitForText(panel.locator('[data-testid=zoom]'), '41%')
    const bcBox = await panel.locator("svg[data-side=lhs]").boundingBox()
    const zoom = 0.41
    const r2 = await node('lhs', 2).locator('rect').evaluate(r => ({
      x: +r.getAttribute('x') + +r.getAttribute('width') / 2, y: +r.getAttribute('y') }))
    const at = { x: bcBox.x + r2.x * zoom, y: bcBox.y + r2.y * zoom - 2 }
    await page.mouse.click(at.x, at.y)
    await waitForText(panel, 'of 2 here')
    const pick1 = await panel.locator('[data-testid=status]').textContent()
    const sel1 = await panel.locator('.diagram-selection').textContent()
    await page.mouse.click(at.x, at.y)
    await waitForText(panel, '2 of 2 here')
    const sel2 = await panel.locator('.diagram-selection').textContent()
    assert.notEqual(sel1, sel2, 'the second click picks the other strand')
    log(`✓ strand picker: ${pick1}; then ${(await panel.locator('[data-testid=status]').textContent())}`)
    await page.screenshot({ path: join(outDir, 'bicat-picker.png'), fullPage: true })
    await panel.locator('[data-testid=zoom-reset]').click()
    await panel.locator('[data-testid=structural]').check()
    await panel.locator('svg[data-side=lhs-structural]').waitFor({ timeout: 60000 })
    const litRegions = await panel.locator('svg[data-side=lhs-structural] text.diagram-region').count()
    assert.ok(litRegions > 0, 'regions in the structure view')
    await page.screenshot({ path: join(outDir, 'bicat-structure.png'), fullPage: true })
    log(`✓ bicategory structure view (${litRegions} region labels)`)
    await panel.locator('[data-testid=structural]').uncheck()
    await selectSet('lhs', [1, 4])
    await accept(bc, 'diagram_rw lhs [h] at {1, 4}')
    await select('lhs', 1, 1)
    await accept(bc, 'diagram_close')
    assert.deepEqual(lean.errors(bc.uri), [])
    log('✓ bicategory proof finished by clicking: non-contiguous selection, set rewrite, close')

    // ---- template glyphs: cups and caps are turning strands, not boxes (M4) ----
    console.log('Cups and caps')
    const rig = await startDoc(join(here, 'fixtures', 'Rigid.lean'))
    await node('lhs', 2).waitFor({ timeout: 180000 })
    for (const [k, glyph] of [[1, 'cup'], [2, 'cap']]) {
      const n = node('lhs', k)
      assert.equal(await n.getAttribute('data-glyph'), glyph, `layer ${k} glyph`)
      assert.equal(await n.locator('rect').count(), 0, `layer ${k} has no box`)
    }
    await page.screenshot({ path: join(outDir, 'rigid.png'), fullPage: true })
    log('✓ the cup and the cap of a snake are drawn as turning strands (data-glyph, no box)')

    // ---- the cup/cap palette entry: a snake inserted on a strand, then straightened (U4) ----
    console.log('Cup/cap palette entry: insert a snake, straighten it')
    await pickStrand('lhs', 0, 0)
    // the entry's pairings are among the checked candidates, tagged cup/cap
    await panel.locator('button[data-kind=cupcap]').first().waitFor({ timeout: 120000 })
    const snake = await panel.locator('button[data-kind=cupcap]').first().getAttribute('data-tactic')
    assert.ok(snake.startsWith('diagram_insert lhs [← @') && snake.includes('RigidPairing.snake_left') &&
      snake.endsWith('X Y _] at 0 wire 0'), `the cup/cap pair pairs X with Y: ${snake}`)
    await waitForText(panel.locator('.diagram-palette-entries'), 'pairings below')
    {
      const v = rig.version
      await panel.locator('[data-testid=palette-cupcap]').click()
      await waitFor(() => rig.version > v, 'the cup/cap edit')
      await ed.settle(rig.uri)
    }
    assert.ok(rig.text.includes(`  ${snake}\n  diagram?`), 'the palette entry inserted the first pairing')
    await node('lhs', 4).waitFor({ timeout: 120000 })
    for (const [k, glyph] of [[1, 'cup'], [2, 'cap'], [3, 'cup'], [4, 'cap']])
      assert.equal(await node('lhs', k).getAttribute('data-glyph'), glyph, `after the insertion, layer ${k} glyph`)
    await page.screenshot({ path: join(outDir, 'rigid-cupcap.png'), fullPage: true })
    log(`✓ palette cup/cap on X → ${snake}: two snakes, drawn with the cup and cap glyphs`)
    for (let n = 0; n < 2; n++) {
      await select('lhs', 1, 2)
      await acceptWhere(rig, t => /^diagram_rw lhs \[[\w.]*RigidPairing\.snake_left\] at 1 2$/.test(t), 'straighten')
    }
    await pickStrand('lhs', 0, 0)
    await acceptWhere(rig, t => t === 'diagram_close', 'close')
    // the fixture's own `exact h` is now redundant: drop it, and the proof by clicking stands alone
    await ed.setText(rig.uri, rig.text.replace(/\n  exact h\n/, '\n'))
    assert.deepEqual(lean.errors(rig.uri), [], 'the snake proof by clicking has errors')
    log('✓ snake inserted from the palette, both snakes straightened, closed: no errors')

    // ---- R1 rebuilt by gestures: an inverse pair inserted on a strand (U4) ----
    console.log('R1 by gestures (insertion of an inverse pair)')
    const ir1 = await startDoc(join(here, 'fixtures', 'InsertR1.lean'))
    await node('lhs', 1).waitFor({ timeout: 180000 })
    await pickStrand('lhs', 1, 0)
    // no dual in a braided category: the cup/cap entry is refused and the source is untouched
    {
      const v = ir1.version, t = ir1.text
      await panel.locator('[data-testid=palette-cupcap]').click()
      await waitForText(panel.locator('[data-testid=unlicensed]'), 'diagram [rule/unlicensed]: a cup/cap pair on `X` requires a dual of `X`, which `RigidPairing` does not provide here')
      assert.equal(ir1.version, v, 'no edit for an unlicensed cup/cap pair')
      assert.equal(ir1.text, t, 'the source is intact')
      await page.screenshot({ path: join(outDir, 'insert-r1-unlicensed.png'), fullPage: true })
      log(`✓ unlicensed: ${(await panel.locator('[data-testid=unlicensed]').textContent()).slice(0, 120)}…`)
    }
    await accept(ir1, 'diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0')
    await node('lhs', 3).waitFor({ timeout: 120000 })
    await page.screenshot({ path: join(outDir, 'insert-r1-pair.png'), fullPage: true })
    await select('lhs', 1, 2)
    await acceptWhere(ir1, t => /^diagram_rw lhs \[← [\w.]*BraidedMonoidal\.hexagon_forward\]$/.test(t), 'hexagon pattern')
    await select('lhs', 1, 1)
    await accept(ir1, 'diagram_rw lhs [← BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom]')
    await select('lhs', 1, 2)
    await acceptWhere(ir1, t => t.startsWith('diagram_rw lhs [Iso.hom_inv_id]'), 'cancel')
    await pickStrand('lhs', 0, 0)
    await acceptWhere(ir1, t => t === 'diagram_close', 'close')
    assert.deepEqual(lean.errors(ir1.uri), [], 'R1 by gestures has errors')
    const ir1Lines = ir1.text.split('\n').filter(l => /^  diagram_/.test(l)).map(l => l.trim())
    log(`✓ R1 rebuilt by gestures, no errors: ${ir1Lines.join(' · ')}`)
    assert.equal(ir1Lines.length, 5, 'insert, hexagon, naturality, cancel, close')

    // ---- R1 rebuilt inside a conventional block: the block commands of PLAN §8.4 ----
    console.log('R1 inside a conventional block (insert, fold, whisker, insert_unit)')
    const br1 = await startDoc(join(here, 'fixtures', 'BlockR1.lean'))
    const dropMarker1 = async () => {
      await ed.setText(br1.uri, br1.text.replace(/\n *diagram\?[^\n]*/, ''))
      if (br1.text.includes('diagram?')) await show(br1, 'diagram?')
    }
    await node('lhs', 1).waitFor({ timeout: 180000 })
    await pickStrand('lhs', 1, 0)
    await panel.locator('[data-testid=block-note]').waitFor({ timeout: 120000 })
    assert.equal(await panel.locator('ul.diagram-candidates button:not([data-block])').count(), 0,
      'inside a block every Insert button inserts a block step')
    // the marker's unapplied `Iso.hom_inv_id` is explained, greyed out, with no Insert button
    {
      const rj = panel.locator('[data-testid=rejected] li.diagram-rejected-move[data-kind=insert]')
      await rj.first().waitFor({ timeout: 120000 })
      assert.equal(await rj.first().getAttribute('data-code'), 'select/ambiguous')
      assert.match(await rj.first().textContent(), /lhs insert ← Iso\.hom_inv_id below .*does not determine what to insert here/)
      log('✓ rejected insertion shown:', (await rj.first().textContent()).slice(0, 120))
    }
    await accept(br1, 'lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)', 'block')
    await node('lhs', 3).waitFor({ timeout: 120000 })
    await select('lhs', 1, 2)
    await accept(br1, 'lhs fold BraidedMonoidal.hexagon_forward', 'block')
    await select('lhs', 1, 1)
    await accept(br1, 'lhs apply ← (BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom)', 'block')
    await select('lhs', 1, 2)
    await accept(br1, 'lhs apply Iso.hom_inv_id', 'block')
    await page.screenshot({ path: join(outDir, 'block-r1.png'), fullPage: true })
    await dropMarker1()
    await node('lhs', 2).waitFor({ timeout: 180000 })
    await select('lhs', 1, 1)
    await accept(br1, 'whisker', 'block')
    await select('lhs', 1, 2)
    await accept(br1, 'lhs apply MonoidObject.one_mul', 'block')
    await dropMarker1()
    await node('lhs', 1).waitFor({ timeout: 180000 })
    await pickStrand('lhs', 0, 0)
    await accept(br1, 'lhs insert_unit above (S) #4', 'block')
    await dropMarker1()
    await ed.settle(br1.uri)
    assert.deepEqual(lean.errors(br1.uri), [])
    const replayB1 = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayBlockR1.lean'), 'utf8')
    assert.ok(replayB1.endsWith(br1.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')))
    log('✓ clicking "Insert step" produced exactly Tests/Widget/ReplayBlockR1.lean')

    // ---- the reader's replacement of a block by a checked diagram-tactic script ----

    // ---- several goals: parallel panes ----
    console.log('Multiple goals')
    const mg = await startDoc(join(here, 'fixtures', 'Multi.lean'))
    await panel.locator('[data-testid=pane-1]').waitFor({ timeout: 180000 })
    assert.equal(await panel.locator('.diagram-pane').count(), 2)
    await page.screenshot({ path: join(outDir, 'multi.png'), fullPage: true })
    await panel.locator('[data-testid=goal-1]').click()
    assert.equal(await panel.locator('.diagram-pane').count(), 1)
    await panel.locator('[data-testid=goals-all]').click()
    // selecting in the second pane asks for moves on goal 2
    await panel.locator('[data-testid=pane-1] svg[data-side=lhs] g.diagram-node[data-layer="1"]').click()
    await panel.locator('[data-testid=pane-1] svg[data-side=lhs] g.diagram-node[data-layer="2"]').click({ modifiers: ['Shift'] })
    await panel.locator('button[data-tactic="diagram_rw lhs [IsComonHom.hom_comul f]"]').waitFor({ timeout: 120000 })
    log('✓ two goal panes, focus one, checked moves for the second goal')
    // inserting it edits the second goal only: the line runs under `on_goal 2`
    const nMulti = ed.edits.length
    await panel.locator('button[data-tactic="diagram_rw lhs [IsComonHom.hom_comul f]"]').click()
    await waitFor(() => ed.edits.length > nMulti, 'the edit for goal 2')
    await ed.settle(mg.uri)
    assert.ok(mg.text.includes('  on_goal 2 => diagram_rw lhs [IsComonHom.hom_comul f]\n  diagram?'), mg.text)
    assert.deepEqual(lean.errors(mg.uri), [], 'the edited document has no errors')
    log('✓ Insert on goal 2 wrote `on_goal 2 => diagram_rw lhs [IsComonHom.hom_comul f]`')

    // ---- cancellation: superseded requests (PLAN §11.2, "cancellation feedback within 200 ms") ----
    console.log('Cancellation of superseded requests')
    mkdirSync(outDir, { recursive: true })
    const cfile = join(outDir, 'CancelBrowser.lean')
    writeFileSync(cfile, readFileSync(join(here, 'fixtures', 'R3.lean'), 'utf8'))
    const cd = await startDoc(cfile)
    // the panel shows this one-goal document (not the two goals of the previous one)
    await eventually(() => panel.locator('.diagram-goal').count(), 1, 'the copy of R3 is shown')
    await node('lhs', 5).waitFor({ timeout: 180000 })
    const exch = 'button[data-tactic="diagram_exchange lhs at 3"]'
    const attr = async a => Number(await panel.getAttribute(`data-${a}`))
    /** Click Insert and wait until the panel shows the request in flight (its answer is held by
     * the harness, so it cannot arrive first), then supersede it by `kind`; time, in the page, the
     * trigger to the DOM showing `limit/cancelled` and to the next frame. */
    const supersede = async (kind, extra) => {
      let release
      ed.held = new Promise(r => { release = r })
      try { return await supersedeHeld(kind, extra) } finally { ed.held = undefined; release() }
    }
    const supersedeHeld = (kind, extra) => page.evaluate(([sel, kind, extra]) => new Promise(async (resolve, reject) => {
      const panel = document.querySelector('[data-testid=diagram-panel]')
      const n0 = Number(panel.dataset.cancelled)
      const state = () => JSON.stringify({ busy: panel.dataset.busy, cancelled: panel.dataset.cancelled,
        discarded: panel.dataset.discarded, readOnly: panel.dataset.readOnly, button: !!panel.querySelector(sel),
        disabled: panel.querySelector(sel)?.disabled, status: panel.querySelector('[data-testid=status]')?.textContent,
        note: panel.querySelector('[data-testid=cancelled]')?.textContent, panels: document.querySelectorAll('[data-testid=diagram-panel]').length })
      // the shown view is for the current version and its moves are checked (`select3`); allow
      // for a re-render in between
      for (const t1 = performance.now(); !panel.querySelector(sel) || panel.querySelector(sel).disabled; await new Promise(r => setTimeout(r, 10)))
        if (performance.now() - t1 > 10000) return reject(new Error(`no enabled Insert button: ${state()}`))
      panel.querySelector(sel).click()
      for (const t1 = performance.now(); panel.dataset.busy !== 'true'; await new Promise(r => setTimeout(r, 5)))
        if (performance.now() - t1 > 5000) return reject(new Error(`the insertion is not in flight: ${state()}`))
      let t0
      const done = () => {
        const st = panel.querySelector('[data-testid=cancelled]')?.textContent ?? ''
        if (Number(panel.dataset.cancelled) <= n0 || !st.includes('[limit/cancelled]')) return false
        const tDom = performance.now()
        requestAnimationFrame(() => resolve({ dom: tDom - t0, frame: performance.now() - t0, status: st }))
        return true
      }
      const obs = new MutationObserver(() => { if (done()) obs.disconnect() })
      obs.observe(panel, { subtree: true, childList: true, characterData: true, attributes: true })
      setTimeout(() => { obs.disconnect(); reject(new Error(`no cancellation feedback within 5 s: ${state()}`)) }, 5000)
      t0 = performance.now()
      if (kind === 'click')
        panel.querySelector('svg[data-side=lhs] g.diagram-node[data-layer="1"]')
          .dispatchEvent(new MouseEvent('click', { bubbles: true }))
      else if (kind === 'cursor') window.infoviewApi.changedCursorLocation(extra)
      else if (kind === 'edit') window.infoviewApi.sentClientNotification('textDocument/didChange', extra)
    }), [exch, kind, extra])
    /** Select lhs layer 3 and wait for its Insert button (a click on the selected layer would
     * deselect it, so click only when another selection is shown), in the view of the document's
     * current version (after an edit run the text is restored: a new version, whose moves the
     * panel checks again). */
    const select3 = async () => {
      await eventually(() => panel.getAttribute('data-doc-version'), String(cd.version), 'the view of the current version')
      const selText = async () => (await panel.locator('.diagram-selection').textContent({ timeout: 200 }).catch(() => '')) ?? ''
      for (let attempt = 0; ; attempt++) {
        if (!(await selText()).startsWith('Selected lhs layers 3..3')) await node('lhs', 3).click()
        try {
          await panel.locator(exch).waitFor({ timeout: 30000 })
          if ((await selText()).startsWith('Selected lhs layers 3..3')) return
        } catch {}
        if (attempt >= 3) throw new Error('could not select lhs layer 3')
      }
    }
    const lat = { click: [], cursor: [], edit: [] }
    const p0c = positionOf(cd.text, 'diagram?')
    for (const [kind, runs] of [['cursor', 30], ['click', 10], ['edit', 5]]) {
      for (let k = 0; k < runs; k++) {
        await show(cd, 'diagram?')
        await select3()
        const nEdits = ed.edits.length, text = cd.text, dropped = await attr('discarded')
        let extra
        if (kind === 'cursor') {
          // to another place inside the marker: the panel stays, the request is superseded
          const at = { line: p0c.line, character: p0c.character + 2 + (k % 4) }
          extra = { uri: cd.uri, range: { start: at, end: at } }
        } else if (kind === 'edit') {
          // the user types a comment after the proof (the server hears of it first, as from VS Code)
          cd.text = text + `-- typed ${k}\n`; cd.version++
          extra = { textDocument: { uri: cd.uri, version: cd.version }, contentChanges: [{ text: cd.text }] }
          lean.notify('textDocument/didChange', extra)
        }
        const r = await supersede(kind, extra)
        lat[kind].push(r)
        // the late answer arrives and is dropped: no edit, the source as it was (or as typed)
        for (const t0 = Date.now(); await attr('discarded') <= dropped; await new Promise(r => setTimeout(r, 50)))
          if (Date.now() - t0 > 120000) throw new Error('the late answer never arrived')
        assert.equal(ed.edits.length, nEdits, `${kind}: the late answer was not applied`)
        assert.equal(cd.text, kind === 'edit' ? text + `-- typed ${k}\n` : text, `${kind}: the source is unchanged`)
        if (kind === 'edit') { await ed.settle(cd.uri); await ed.setText(cd.uri, text) }
      }
      log(`✓ ${kind}: ${runs} superseded insertions, each shown cancelled and its late answer dropped: ${lat[kind][0].status.slice(0, 120)}`)
    }
    const q = (xs, p) => { const a = [...xs].sort((x, y) => x - y); return a[Math.min(a.length - 1, Math.ceil(p * a.length) - 1)] }
    const summary = Object.fromEntries(Object.entries(lat).map(([k, rs]) => [k, {
      runs: rs.length,
      domP50: +q(rs.map(r => r.dom), 0.5).toFixed(1), domP95: +q(rs.map(r => r.dom), 0.95).toFixed(1),
      frameP50: +q(rs.map(r => r.frame), 0.5).toFixed(1), frameP95: +q(rs.map(r => r.frame), 0.95).toFixed(1),
      frameMax: +Math.max(...rs.map(r => r.frame)).toFixed(1),
    }]))
    writeFileSync(join(outDir, 'cancel-latency.json'), JSON.stringify(summary, null, 2) + '\n')
    for (const [k, v] of Object.entries(summary)) {
      log(`  ${k}: feedback in the DOM p50 ${v.domP50} ms, p95 ${v.domP95} ms; painted (next frame) p50 ${v.frameP50} ms, p95 ${v.frameP95} ms, max ${v.frameMax} ms (${v.runs} runs)`)
      assert.ok(v.frameP95 < 200, `${k}: cancellation feedback p95 ${v.frameP95} ms ≥ 200 ms`)
    }
    log('✓ cancellation feedback within 200 ms (p95) for clicks, cursor moves and edits')
    // the cursor leaves the marker: the panel goes, and its late answer is still never applied
    {
      await show(cd, 'diagram?')
      await select3()
      const nEdits = ed.edits.length, text = cd.text, nDebug = consoleDebug.length
      await panel.locator(exch).click()
      await ed.setCursor(cd.uri, { line: 0, character: 0 })
      for (const t0 = Date.now(); !consoleDebug.slice(nDebug).some(m => m.includes('dropped the late answer')); await new Promise(r => setTimeout(r, 50)))
        if (Date.now() - t0 > 120000) throw new Error('the late answer of the closed panel never arrived')
      await new Promise(r => setTimeout(r, 300))
      assert.equal(ed.edits.length, nEdits, 'the closed panel applied no edit')
      assert.equal(cd.text, text)
      log(`✓ cursor moved off the marker while inserting: the panel closed and dropped the late answer (${consoleDebug.slice(nDebug).find(m => m.includes('dropped')).slice(0, 100)})`)
    }

    // ---- read-only documents: the panel says so before any click ----
    console.log('Read-only document')
    const rofile = join(outDir, 'ReadOnlyBrowser.lean')
    writeFileSync(rofile, readFileSync(join(here, 'fixtures', 'R3.lean'), 'utf8'))
    chmodSync(rofile, 0o444)
    let roWritable = true
    try { accessSync(rofile, fsc.W_OK) } catch { roWritable = false }
    if (roWritable) log('(skipped: this user can write a file without write permission)')
    else try {
      const ro = await startDoc(rofile)
      const note = panel.locator('[data-testid=read-only]')
      await note.waitFor({ timeout: 180000 })
      assert.equal(await panel.getAttribute('data-read-only'), 'true')
      await waitForText(note, 'Edits are unavailable: the file `ReadOnlyBrowser.lean` is read-only')
      log(`✓ before any click: ${(await note.textContent()).slice(0, 120)}`)
      await select('lhs', 3, 3)
      const b = panel.locator(exch)
      await b.waitFor({ timeout: 120000 })
      assert.ok(await b.isDisabled(), 'Insert is disabled')
      assert.match(await b.getAttribute('title'), /edits are unavailable/)
      assert.ok(await panel.locator('[data-testid=undo]').isDisabled(), 'Undo is disabled')
      const nEdits = ed.edits.length, nCopied = ed.copied.length
      await b.click({ force: true })
      await panel.locator('ul.diagram-candidates a[title="copy the step"]').first().click()
      await waitFor(() => ed.copied.length > nCopied, 'the copy')
      assert.equal(ed.copied[ed.copied.length - 1], 'diagram_exchange lhs at 3')
      await new Promise(r => setTimeout(r, 300))
      assert.equal(ed.edits.length, nEdits, 'no edit of a read-only file')
      assert.equal(ro.text, readFileSync(rofile, 'utf8'))
      await page.screenshot({ path: join(outDir, 'read-only.png'), fullPage: true })
      log('✓ read-only: moves checked and shown, Insert and Undo disabled, the step can be copied; no edit')
    } finally { chmodSync(rofile, 0o644) }

    // ---- duplicate display names and long Unicode labels ----
    console.log('Duplicate display names and long Unicode labels')
    const lb = await startDoc(join(here, 'fixtures', 'Labels.lean'))
    await eventually(() => panel.locator('svg[data-side=lhs] g.diagram-node text').allTextContents(), ['e', 'g', 'e'],
      'two layers labelled e', 180000)
    await select('lhs', 3, 3)
    await panel.locator('button[data-tactic="diagram_rw lhs [he] at 3 3"]').waitFor({ timeout: 120000 })
    assert.deepEqual(await panel.locator('ul.diagram-candidates button[data-tactic]').evaluateAll(bs => bs.map(b => b.dataset.tactic)),
      ['diagram_rw lhs [he] occ 2', 'diagram_rw lhs [he] at 3 3'])
    assert.equal(await panel.locator('li.diagram-rejected-move[data-tactic="diagram_rw lhs [hA] at 3 3"]').getAttribute('data-code'), 'select/no-match')
    await accept(lb, 'diagram_rw lhs [he] occ 2')
    await eventually(() => panel.locator('svg[data-side=lhs] g.diagram-node').evaluateAll(gs => gs.map(g => g.getAttribute('aria-label'))),
      ['layer 1: e', 'layer 2: g'], 'occ 2 rewrote the second e')
    log('✓ two layers displayed `e`: the second one is rewritten by `occ 2`, `hA` is refused there')
    await select('lhs', 1, 1)
    await accept(lb, 'diagram_rw lhs [hA]')
    await select('lhs', 1, 1)
    await accept(lb, 'diagram_close')
    const longName = '𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über'
    await show(lb, 'diagram?')
    await node('lhs', 2).waitFor({ timeout: 180000 })
    {
      const facts = await panel.locator('svg[data-side=lhs]').evaluate(svg => {
        const W = svg.width.baseVal.value
        return [...svg.querySelectorAll('g.diagram-node')].map(g => {
          const r = g.querySelector('rect'), t = g.querySelector('text.diagram-node-label')
          const bb = t.getBBox()
          return { label: t.textContent, title: g.querySelector('title').textContent,
            x: +r.getAttribute('x'), w: +r.getAttribute('width'), tx: bb.x, tw: bb.width, W }
        })
      })
      const lone = /[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?<![\uD800-\uDBFF])[\uDC00-\uDFFF]/
      const [a, b] = facts
      assert.ok(a.label.endsWith('…') && longName.startsWith(a.label.slice(0, -1)), `shortened at a character: ${a.label}`)
      assert.ok(!lone.test(a.label), 'no half of a surrogate pair')
      assert.equal(a.title, `1: ${longName}`, 'the tooltip has the whole label')
      assert.equal(b.label, '«逆向きの射»')
      for (const f of facts) {
        assert.ok(f.tx >= f.x - 0.5 && f.tx + f.tw <= f.x + f.w + 0.5, `the label ${f.label} fits its box: text ${f.tx.toFixed(1)}+${f.tw.toFixed(1)}, box ${f.x.toFixed(1)}+${f.w}`)
        assert.ok(f.x >= 0 && f.x + f.w <= f.W, `the box of ${f.label} is inside the diagram`)
      }
      const list = await panel.locator('ol.diagram-layer-list[data-side=lhs]').textContent()
      assert.ok(list.includes(longName) && list.includes('«逆向きの射»'), 'the layer list has the whole labels')
      await page.screenshot({ path: join(outDir, 'labels-long.png'), fullPage: true })
      log(`✓ long labels: drawn "${a.label}" and "${b.label}" inside their boxes, whole in the tooltip and the layer list`)
    }
    const beforeLong = lb.text
    await select('lhs', 1, 2)
    await accept(lb, 'diagram_rw lhs [«長い名前🙂»]')
    await panel.locator('[data-testid=undo]').click()
    await waitFor(() => lb.text === beforeLong, 'undo of the line with CJK and an emoji')
    await ed.settle(lb.uri)
    log('✓ the line with CJK characters and an emoji inserted and undone exactly (UTF-16 ranges)')
    await show(lb, 'diagram?')
    await select('lhs', 1, 2)
    await accept(lb, 'diagram_rw lhs [«長い名前🙂»]')
    await pickStrand('lhs', 0, 0)
    await acceptWhere(lb, t => t === 'diagram_close', 'close')
    assert.deepEqual(lean.errors(lb.uri), [])
    const replayL = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayLabels.lean'), 'utf8')
    assert.ok(replayL.endsWith(lb.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')))
    log('✓ clicking produced exactly Tests/Widget/ReplayLabels.lean')

    // ---- the proof reader on verbatim Mathlib source ----
    console.log('Proof reader (verbatim Mathlib source)')
    const rd = await ed.open(readingCopy(...READ_R1).file)
    await ed.settle(rd.uri)
    const rpos = positionOf(rd.text, 'rw [braiding_leftUnitor_aux₁]')
    await ed.setCursor(rd.uri, rpos)
    const reader = page.locator('[data-testid=diagram-reader]').first()
    await reader.locator('[data-testid=section-calc]').waitFor({ timeout: 180000 })
    const nSteps = await reader.locator('[data-testid=section-calc] [data-testid=proof-step]').count()
    assert.equal(nSteps, 7)
    await reader.locator('[data-testid=expand-all]').check()
    await reader.locator('[data-testid=section-calc] [data-testid=calc-relation] svg').first().waitFor()
    const nSvg = await reader.locator('[data-testid=section-calc] svg').count()
    assert.ok(nSvg >= 14, `each calc step shows its two sides (${nSvg} diagrams)`)
    const nStruct = await reader.locator('[data-testid=section-calc] [data-testid=structural-only]').count()
    await page.screenshot({ path: join(outDir, 'reader-r1.png'), fullPage: true })
    log(`✓ reader: ${nSteps} calc steps, ${nSvg} diagrams, ${nStruct} marked structural-only`)

    // replace a block: the R3 branch of the verbatim Mathlib proof, in a downstream reading copy
    const rd3 = await ed.open(readingCopy(...READ_R3).file)
    await ed.settle(rd3.uri)
    await ed.setCursor(rd3.uri, positionOf(rd3.text, 'rw [antipode_left]'))
    const branch = reader.locator('[data-testid=section-tactics]').filter({ hasText: '(6 steps)' })
    await branch.locator('[data-testid=replace-from]').first().waitFor({ timeout: 180000 })
    await branch.locator('[data-testid=replace-from]').first().click()
    const script = branch.locator('[data-testid=replacement-script]')
    await script.waitFor({ timeout: 180000 })
    const expected = readFileSync(join(here, 'fixtures', 'ReplaceR3.txt'), 'utf8').split('\n').map(l => l.trim()).filter(l => l)
    assert.deepEqual((await script.textContent()).split('\n'), expected, 'the script shown is fixtures/ReplaceR3.txt')
    const v3 = rd3.version
    await branch.locator('[data-testid=replacement-apply]').click()
    await waitFor(() => rd3.version > v3, 'the replacement edit')
    await ed.settle(rd3.uri)
    assert.deepEqual(lean.errors(rd3.uri), [], 'the reading copy elaborates with the replacement')
    await page.screenshot({ path: join(outDir, 'reader-replace.png'), fullPage: true })
    log(`✓ reader: "replace from here" → ${expected.length}-line checked script, applied to the reading copy, no errors`)

    // ---- n-dimensional viewer ----
    console.log('n-dimensional viewer (#diagram_view) in the real InfoView')
    const vd = await ed.open(join(here, 'fixtures', 'View.lean'))
    await show(vd, '#diagram_view halfBraidCell')
    const viewer = page.locator('[data-testid=diagram-viewer]').first()
    // a 3-diagram: the row of its five frames, each an actual slice drawn from the shared buffers
    const frames = viewer.locator('[data-testid=frames]')
    await frames.locator('[data-testid=frame-4] svg').waitFor({ timeout: 180000 })
    const vertsIn = async loc => loc.locator('g.nslice-vertex').evaluateAll(gs => gs.map(g => g.dataset.gen))
    // each frame is fetched on its own: frame-4 being drawn says nothing about the others
    await eventually(() => vertsIn(frames.locator('[data-testid=frame-0]')), ['a', 'b'], 'frame R0 of the half braid')
    await eventually(() => vertsIn(frames.locator('[data-testid=frame-2]')), ['a', 'b'], 'frame R1 of the half braid')
    const cy = async (loc, gen) => Number(await loc.locator(`g.nslice-vertex[data-gen=${gen}] circle`).getAttribute('cy'))
    const cx = async (loc, gen) => Number(await loc.locator(`g.nslice-vertex[data-gen=${gen}] circle`).getAttribute('cx'))
    const f0 = frames.locator('[data-testid=frame-0]'), f2 = frames.locator('[data-testid=frame-2]'), f4 = frames.locator('[data-testid=frame-4]')
    assert.ok(await cy(f0, 'a') < await cy(f0, 'b'), 'R0 is a ; b: a above b (source at the top)')
    assert.equal(await cy(f2, 'a'), await cy(f2, 'b'), 'R1: a and b side by side')
    assert.ok(await cx(f2, 'a') < await cx(f2, 'b'), 'R1: a left of b')
    assert.ok(await cy(f4, 'b') < await cy(f4, 'a'), 'R2 is b ; a')
    await page.screenshot({ path: join(outDir, 'viewer-halfbraid-frames.png'), fullPage: true })
    log('✓ explorer: half braid frames R0 = a ; b, R1 = a | b, R2 = b ; a')
    // lock R0, pick the occurrence of a; the display flip moves it, the occurrence stays
    await f0.locator('button').click()
    await waitForText(viewer.locator('[data-testid=breadcrumbs]'), 'dim 3 @ R0')
    const one = viewer.locator('svg[data-testid=slice-svg][data-path="0"]')
    await one.waitFor({ timeout: 120000 })
    await one.locator('g.nslice-vertex[data-gen=a]').click()
    await waitForText(viewer.locator('[data-testid=picked]'), 'a (dim 2) at R0 S0')
    const occA = await one.locator('g.nslice-vertex[data-gen=a]').getAttribute('data-occ')
    const ya = await cy(one, 'a'), yb = await cy(one, 'b')
    await viewer.locator('[data-testid=flip]').check()
    await eventually(async () => await cy(one, 'a') > await cy(one, 'b'), true, 'flipped: source at the bottom')
    assert.equal(await one.locator('g.nslice-vertex[data-gen=a]').getAttribute('data-occ'), occA, 'the occurrence is unchanged')
    assert.ok(ya < yb)
    await viewer.locator('[data-testid=flip]').uncheck()
    await page.screenshot({ path: join(outDir, 'viewer-halfbraid-r0.png'), fullPage: true })
    // step to S0 with the axis buttons, then unlock by the breadcrumb
    await viewer.locator('[data-testid=axis-next-0]').click()
    await waitForText(viewer.locator('[data-testid=breadcrumbs]'), 'dim 3 @ S0')
    await viewer.locator('[data-testid=crumb-root]').click()
    await frames.locator('[data-testid=frame-4] svg').waitFor({ timeout: 120000 })
    log(`✓ explorer: lock R0, pick a (occurrence ${occA}), flip display, step to S0, unlock`)

    // a 3-cell with wires: associativity of a monoid object
    await show(vd, '#diagram_view assocCell')
    await waitForText(viewer.locator('summary').first(), 'assocCell')
    await frames.locator('[data-testid=frame-2] svg').waitFor({ timeout: 180000 })
    const fa0 = frames.locator('[data-testid=frame-0]')
    await eventually(() => vertsIn(fa0), ['m', 'm'], 'frame R0 of assoc')
    assert.ok(await fa0.locator('g.nslice-wire[data-gen=f]').count() >= 5, 'R0 = (m f) ; m has its f wires')
    await eventually(() => vertsIn(frames.locator('[data-testid=frame-1]')), ['assoc'], 'frame S0 of assoc')
    await page.screenshot({ path: join(outDir, 'viewer-assoc-frames.png'), fullPage: true })
    await fa0.locator('g.nslice-wire[data-gen=f]').first().click()
    await waitForText(viewer.locator('[data-testid=picked]'), 'f (dim 1) at R0')
    log('✓ explorer: assoc frames R0 = (m f) ; m with wires, S0 = assoc; a wire picks its occurrence')
    // the 3D view (WebGL2): a click goes through the id buffer to the precise occurrence, and
    // the linked 2D slice shows it selected
    await viewer.locator('[data-testid=mode-3d]').click()
    const canvas = viewer.locator('[data-testid=gl-canvas]')
    await canvas.waitFor({ timeout: 120000 })
    const screen = JSON.parse(await canvas.getAttribute('data-screen'))
    const pts = await page.evaluate(() => {
      const c = document.querySelector('[data-testid=gl-canvas]')
      return c ? 'ok' : 'none'
    })
    assert.equal(pts, 'ok')
    assert.ok(screen.length >= 3, `singular strata on screen: ${JSON.stringify(screen)}`)
    await page.screenshot({ path: join(outDir, 'viewer-assoc-3d.png'), fullPage: true })
    let pickedAssoc = false, pickedM = false
    for (const p of screen) {
      await canvas.click({ position: { x: p.x, y: p.y } })
      const want = p.occ.split('.').map(Number)
      const names = want.map(h => h % 2 === 0 ? `R${h / 2}` : `S${(h - 1) / 2}`).join(' ')
      // wait (bounded) for the selection to show this pick; if it never does, another stratum won
      const pickedText = async () => (await viewer.locator('[data-testid=picked]').textContent({ timeout: 1000 }).catch(() => '')) ?? ''
      let txt = await pickedText()
      for (const t1 = Date.now(); !txt.includes(`at ${names}`) && Date.now() - t1 < 2000; txt = await pickedText())
        await new Promise(r => setTimeout(r, 50))
      if (!txt.includes(`at ${names}`)) continue // occluded by another stratum: the nearest id won
      const linked = viewer.locator('[data-testid=linked-slice]')
      await linked.locator('svg').waitFor({ timeout: 60000 })
      if (txt.startsWith('Selected: assoc')) pickedAssoc = true
      if (txt.startsWith('Selected: m')) {
        pickedM = true
        assert.equal(await linked.locator(`g.nslice-vertex[data-occ="${p.occ}"]`).count(), 1, 'the linked slice holds the picked occurrence')
      }
    }
    assert.ok(pickedAssoc && pickedM, `picked assoc (${pickedAssoc}) and an m line (${pickedM}) through the id buffer`)
    // which WebGL2 implementation drew it: in headless Chromium, the software renderer
    const renderer = await page.evaluate(() => {
      const gl = document.querySelector('[data-testid=gl-canvas]').getContext('webgl2')
      const ext = gl.getExtension('WEBGL_debug_renderer_info')
      return ext ? gl.getParameter(ext.UNMASKED_RENDERER_WEBGL) : gl.getParameter(gl.RENDERER)
    })
    log(`  WebGL2 renderer: ${renderer}`)
    await page.screenshot({ path: join(outDir, 'viewer-assoc-3d-picked.png'), fullPage: true })
    log('✓ 3D view (WebGL2): id-buffer picks of assoc and of an m line give their occurrences; the linked 2D slice selects them')
    // context loss: the SVG slices take over
    await page.evaluate(() => {
      window.__lc = document.querySelector('[data-testid=gl-canvas]').getContext('webgl2').getExtension('WEBGL_lose_context')
      window.__lc.loseContext()
    })
    await viewer.locator('[data-testid=gl-fallback] [data-testid=frames] [data-testid=frame-2] svg').waitFor({ timeout: 60000 })
    await waitForText(viewer.locator('[data-testid=gl-fallback]'), 'the WebGL context was lost')
    assert.ok(!(await canvas.isVisible()), 'the lost canvas is hidden')
    log('✓ 3D view: after a lost WebGL context the SVG frames are shown')
    // the context is restored: the 3D view is drawn again, and picks again
    await page.evaluate(() => window.__lc.restoreContext())
    await canvas.waitFor({ state: 'visible', timeout: 60000 })
    await eventually(() => viewer.locator('[data-testid=gl-fallback]').count(), 0, 'the fallback goes when the context is restored')
    {
      let again = false
      for (const p of JSON.parse(await canvas.getAttribute('data-screen'))) {
        await canvas.click({ position: { x: p.x, y: p.y } })
        const want = p.occ.split('.').map(Number).map(h => h % 2 === 0 ? `R${h / 2}` : `S${(h - 1) / 2}`).join(' ')
        try { await waitForText(viewer.locator('[data-testid=picked]'), `at ${want}`, 2000); again = true; break } catch {}
      }
      assert.ok(again, 'a pick through the id buffer after the restore')
    }
    log('✓ 3D view: a restored context is used again (drawn and picked through the id buffer)')
    await viewer.locator('[data-testid=mode-explore]').click()

    await show(vd, '#diagram_view wCell')
    await waitForText(viewer.locator('summary').first(), 'wCell')
    await viewer.locator('[data-testid=axis-select-0]').waitFor({ timeout: 180000 })
    await waitForText(viewer, 'S0 · w')
    await viewer.locator('[data-testid=axis-select-0]').selectOption('0')
    await waitForText(viewer, 'dim 4 @ R0')
    await viewer.locator('[data-testid=axis-select-1]').selectOption('1')
    await waitForText(viewer, 'dim 3 @ S0')
    await waitForText(viewer.locator('[data-testid=list-view]'), 'h (dim 3)')
    await page.screenshot({ path: join(outDir, 'viewer-w.png'), fullPage: true })
    log('✓ viewer: lock dim 4 at R0 (h ; k), then dim 3 at S0: the frame meets h')
    // the movie of the 4-cell: three 3-dimensional frames, each shown as its row of 2D frames
    await viewer.locator('[data-testid=crumb-root]').click()
    await viewer.locator('[data-testid=mode-movie]').click()
    const movie = viewer.locator('[data-testid=movie]')
    const frameName = () => movie.locator('[data-testid=movie-frame]').textContent()
    await movie.waitFor({ timeout: 120000 })
    await eventually(frameName, 'R0', 'the movie starts at R0')
    await eventually(() => vertsIn(movie.locator('[data-testid=frames] [data-testid=frame-1]')), ['h'], 'frame R0 = h ; k')
    await movie.locator('[data-testid=movie-next-event]').click()
    await eventually(frameName, 'S0', 'next event: S0')
    await waitForText(movie, 'event w')
    await waitForText(movie.locator('[data-testid=movie-event-checked]'), 'R0 ⇒ R1 checked')
    // the 3-dimensional frame S0 is fetched (the movie shows R0 meanwhile), then each of its
    // 2D frames is fetched on its own
    await eventually(() => movie.locator('[data-testid=movie-loading]').count(), 0, 'the movie frame S0 is fetched')
    await eventually(() => vertsIn(movie.locator('[data-testid=frames] [data-testid=frame-1]')), ['w'], 'frame S0 meets w')
    await page.screenshot({ path: join(outDir, 'viewer-movie-w-event.png'), fullPage: true })
    await movie.locator('[data-testid=movie-target]').click()
    await eventually(frameName, 'R1', 'target: R1')
    await movie.locator('[data-testid=movie-source]').click()
    await eventually(frameName, 'R0', 'source: R0')
    await movie.locator('[data-testid=movie-step-next]').click()
    await eventually(frameName, 'S0', 'step: S0')
    await movie.locator('[data-testid=movie-scrub]').fill('2')
    await eventually(frameName, 'R1', 'scrub to 2: R1')
    // play at 4 frames per second with loop: the frame advances and wraps
    await movie.locator('[data-testid=movie-speed]').selectOption('4')
    /** Play for `ms`: the frames seen and the number of frame changes. */
    const play = async ms => {
      await movie.locator('[data-testid=movie-play]').click()
      const seen = new Set()
      let changes = 0, last = await frameName()
      for (const t2 = Date.now(); Date.now() - t2 < ms; await new Promise(r => setTimeout(r, 40))) {
        const f = await frameName()
        seen.add(f)
        if (f !== last) { changes++; last = f }
      }
      await movie.locator('[data-testid=movie-play]').click()
      return { seen: [...seen].sort(), changes }
    }
    const fast = await play(4000)
    assert.deepEqual(fast.seen, ['R0', 'R1', 'S0'], 'playing visits every frame and loops')
    assert.ok(fast.changes >= 10, `4 frames per second: ${fast.changes} changes in 4 s`)
    log(`✓ movie: source/target, step, scrub, next-event (S0 · w, its boundaries checked), play with loop at 4× (${fast.changes} frame changes in 4 s)`)
    // reduced motion (prefers-reduced-motion: reduce): the movie plays at most one frame per second
    await page.emulateMedia({ reducedMotion: 'reduce' })
    await movie.locator('[data-testid=movie-reduced]').waitFor({ timeout: 10000 })
    assert.equal(await movie.getAttribute('data-reduced-motion'), 'true')
    assert.equal(await movie.getAttribute('data-rate'), '1', 'the 4× speed plays at 1×')
    const slow = await play(4000)
    assert.ok(slow.changes >= 2 && slow.changes <= 5, `reduced motion: ${slow.changes} frame changes in 4 s`)
    // and nothing in the panels is animated by CSS
    const anims = await page.evaluate(() => document.getAnimations().filter(a =>
      a.effect?.target?.closest?.('[data-testid=diagram-viewer], [data-testid=diagram-panel], [data-testid=diagram-reader]')).length)
    assert.equal(anims, 0, 'no CSS animations or transitions in the panels')
    await page.screenshot({ path: join(outDir, 'viewer-movie-reduced.png'), fullPage: true })
    await page.emulateMedia({ reducedMotion: 'no-preference' })
    await eventually(() => movie.locator('[data-testid=movie-reduced]').count(), 0, 'the preference is followed live')
    assert.equal(await movie.getAttribute('data-rate'), '4')
    log(`✓ reduced motion: the movie plays at most 1 frame per second (${slow.changes} frame changes in 4 s at the 4× setting), no CSS animation; followed live`)
    await viewer.locator('[data-testid=mode-explore]').click()
    // no WebGL2 at all: the 3D view of the half braid falls back to SVG slices
    await page.evaluate(() => {
      const orig = HTMLCanvasElement.prototype.getContext
      window.__origGetContext = orig
      HTMLCanvasElement.prototype.getContext = function (k, ...a) { return k === 'webgl2' ? null : orig.call(this, k, ...a) }
    })
    await show(vd, '#diagram_view halfBraidCell')
    await waitForText(viewer.locator('summary').first(), 'halfBraidCell')
    await viewer.locator('[data-testid=mode-3d]').click()
    await waitForText(viewer.locator('[data-testid=gl-fallback]'), 'WebGL2 is not available')
    await viewer.locator('[data-testid=gl-fallback] [data-testid=frame-4] svg').waitFor({ timeout: 60000 })
    await page.screenshot({ path: join(outDir, 'viewer-nowebgl.png'), fullPage: true })
    log('✓ 3D view without WebGL2: SVG slices')
    await page.evaluate(() => { HTMLCanvasElement.prototype.getContext = window.__origGetContext })
    // WebGL2 present but its shaders do not compile (a broken driver): the SVG slices as well
    await viewer.locator('[data-testid=mode-explore]').click()
    await page.evaluate(() => {
      const P = WebGL2RenderingContext.prototype
      window.__origShaderParam = P.getShaderParameter
      P.getShaderParameter = function (s, k) { return k === this.COMPILE_STATUS ? false : window.__origShaderParam.call(this, s, k) }
    })
    await viewer.locator('[data-testid=mode-3d]').click()
    await waitForText(viewer.locator('[data-testid=gl-fallback]'), 'the WebGL2 shaders did not compile')
    await viewer.locator('[data-testid=gl-fallback] [data-testid=frame-4] svg').waitFor({ timeout: 60000 })
    await page.evaluate(() => { WebGL2RenderingContext.prototype.getShaderParameter = window.__origShaderParam })
    await viewer.locator('[data-testid=mode-explore]').click()
    log('✓ 3D view with shaders that do not compile: SVG slices')

    // ---- internal editor: picks drive checked steps ----
    console.log('internal editor (diagram? internal) in the real InfoView')
    const ie = await ed.open(join(here, 'fixtures', 'InternalEdit.lean'))
    const at2 = 'diagram? internal using Mon\n    start fff'
    const moveBtn = line => viewer.locator(`[data-testid=internal-moves] button[data-line="${line}"]`)
    const doMove = async (line) => {
      await moveBtn(line).waitFor({ timeout: 120000 })
      const v = ie.version
      await moveBtn(line).click()
      await waitFor(() => ie.version > v, `edit for ${line}`)
      await ed.settle(ie.uri)
      log(`✓ clicked → ${line}`)
    }
    const wireAt = occ => viewer.locator(`svg[data-testid=slice-svg] g.nslice-wire[data-occ="${occ}"]`).first()
    await show(ie, at2)
    await waitForText(viewer.locator('summary').first(), 'current cell')
    await wireAt('0.3').waitFor({ timeout: 180000 }).catch(async e => {
      await page.screenshot({ path: join(outDir, 'failure.png'), fullPage: true })
      console.error('viewer html:', (await viewer.innerHTML()).slice(0, 3000))
      throw e
    })
    await wireAt('0.3').click()
    await waitForText(viewer.locator('[data-testid=internal-moves]'), 'attach m at target #2')
    await page.screenshot({ path: join(outDir, 'iedit-2d-moves.png'), fullPage: true })
    await doMove('attach m at target #2')
    await wireAt('2.1').waitFor({ timeout: 120000 })
    await wireAt('2.1').click()
    await doMove('attach m at target')
    await wireAt('4.1').waitFor({ timeout: 120000 })
    await wireAt('4.1').click()
    await doMove('finish f1')
    assert.ok(ie.text.includes('    attach m at target #2\n    attach m at target\n    finish f1'), 'the 2D steps are in the source')
    // 3D: pick an m line in the WebGL2 view of the identity on (m f) ; m, attach assoc
    await show(ie, 'diagram? internal using Mon\n    start monL')
    await waitForText(viewer.locator('summary').first(), '(3-diagram)')
    await viewer.locator('[data-testid=mode-3d]').click()
    const cv = viewer.locator('[data-testid=gl-canvas]')
    await cv.waitFor({ timeout: 120000 })
    const sc = JSON.parse(await cv.getAttribute('data-screen'))
    let moved = false
    for (const p of sc) {
      await cv.click({ position: { x: p.x, y: p.y } })
      try { await moveBtn('attach assoc at target').waitFor({ timeout: 5000 }); moved = true; break } catch {}
    }
    assert.ok(moved, '3D pick offers attach assoc')
    await page.screenshot({ path: join(outDir, 'iedit-3d-moves.png'), fullPage: true })
    await doMove('attach assoc at target')
    const topFrame = viewer.locator('[data-testid=frames] [data-testid=frame-2]')
    await topFrame.locator('g.nslice-vertex').first().waitFor({ timeout: 120000 })
    // every point from a vertex's dot to its label picks the vertex, not a wire's hit area
    // (whatever the fonts: Playwright clicks the centre of the vertex's bounding box)
    const stolen = await viewer.evaluate(v => [...v.querySelectorAll('[data-testid=frames] g.nslice-vertex')].flatMap(g => {
      const c = g.querySelector('circle').getBoundingClientRect(), t = g.querySelector('text').getBoundingClientRect()
      const b = g.getBoundingClientRect(), y = c.y + c.height / 2, pts = [[b.x + b.width / 2, b.y + b.height / 2]]
      for (let x = c.x + c.width / 2; x <= t.x + 1; x += 0.5) pts.push([x, y])
      return pts.filter(([x, y]) => document.elementFromPoint(x, y)?.closest('g.nslice-vertex') !== g).map(() => g.dataset.occ)
    }))
    assert.deepEqual(stolen, [], 'no wire hit area covers a vertex between its dot and its label')
    await topFrame.locator('g.nslice-vertex').first().click()
    await doMove('finish monR')
    assert.deepEqual(lean.errors(ie.uri), [], 'the edited fixture has no errors')
    const ieReplay = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayInternalEdit.lean'), 'utf8')
    const ieBody = t => t.split('\n').filter(l => !l.includes('-- editor only') && !l.startsWith('-- GENERATED') && !l.startsWith('-- inserted')).join('\n')
    assert.equal(ieBody(ie.text), ieBody(ieReplay), 'the clicked document equals ReplayInternalEdit.lean')
    log('✓ internal editor: 2D picks → attach m #2, attach m, finish; 3D pick → attach assoc, finish; equals the replay')

    // ---- internal editor: contract / expand picks at both ends, with a bias ----
    console.log('internal editor moves (contract / expand, at target and source, bias) in the real InfoView')
    const im = await ed.open(join(here, 'fixtures', 'InternalMoves.lean'))
    const doMoveIn = async (line) => {
      await moveBtn(line).waitFor({ timeout: 120000 })
      const v = im.version
      await moveBtn(line).click()
      await waitFor(() => im.version > v, `edit for ${line}`)
      await ed.settle(im.uri)
      log(`✓ clicked → ${line}`)
    }
    // a vertex lies under the hit area of its wires: send the click to the vertex itself
    const vertexAt = occ => viewer.locator(`g.nslice-vertex[data-occ="${occ}"]`).first()
    const finishAt = async (line) => {
      const top = viewer.locator('[data-testid=frames] [data-testid=frame-4] g.nslice-vertex').first()
      await top.waitFor({ state: 'attached', timeout: 180000 })
      await top.dispatchEvent('click')
      await doMoveIn(line)
    }
    // after `k` moves the cell has `k` cospans: wait for its top frame, so that a pick does not
    // reach the previous view
    const frameOf = k => viewer.locator(`[data-testid=frames] [data-testid=frame-${2 * k}]`)
    const pick = async (occ, line, k) => {
      await frameOf(k).waitFor({ state: 'attached', timeout: 180000 })
      await vertexAt(occ).waitFor({ state: 'attached', timeout: 180000 })
      await vertexAt(occ).dispatchEvent('click')
      await doMoveIn(line)
    }
    await show(im, 'diagram? internal using Beads\n    start beads')
    await waitForText(viewer.locator('summary').first(), 'current cell')
    await vertexAt('0.1.1').waitFor({ state: 'attached', timeout: 180000 })
    await vertexAt('0.1.1').dispatchEvent('click')
    await waitForText(viewer.locator('[data-testid=internal-moves]'), 'contract at source s0 2')
    await page.screenshot({ path: join(outDir, 'imoves-contract.png'), fullPage: true })
    await doMoveIn('contract at target s0 2')
    await pick('2.1.1', 'expand at target s0 s0 forward', 1)
    await finishAt("finish beads'")
    await show(im, 'diagram? internal using Sc\n    start phiPsi')
    await waitForText(viewer.locator('summary').first(), 'current cell')
    const phi = viewer.locator('g.nslice-vertex[data-occ="0.1.1"][data-gen="φ"]').first()
    await phi.waitFor({ state: 'attached', timeout: 180000 })
    await phi.dispatchEvent('click')
    await waitForText(viewer.locator('[data-testid=internal-moves]'), 'contract at source s0 2 bias higher')
    await page.screenshot({ path: join(outDir, 'imoves-bias.png'), fullPage: true })
    await doMoveIn('contract at source s0 2 bias higher')
    await pick('0.1.1', 'expand at source s0 s0 backward', 1)
    await finishAt('finish phiPsi')
    assert.deepEqual(lean.errors(im.uri), [], 'the edited moves fixture has no errors')
    const imReplay = readFileSync(join(pkg, 'Tests', 'Widget', 'ReplayInternalMoves.lean'), 'utf8')
    assert.equal(ieBody(im.text), ieBody(imReplay), 'the clicked document equals ReplayInternalMoves.lean')
    log('✓ internal editor moves: contract, expand, finish at the target; biased contract, expand, finish at the source; equals the replay')

    // ---- rejected moves: greyed out with the reason, never inserted (PLAN §11.1 item 4) ----
    console.log('Rejected moves in the real InfoView')
    const rj = await ed.open(join(here, 'fixtures', 'Rejected.lean'))
    const rjOrig = rj.text
    const rejectedMove = async (needle, goalText, choose, tactic, code, reason) => {
      await show(rj, needle)
      await waitForText(panel, goalText)
      await choose()
      const li = panel.locator(`li.diagram-rejected-move[data-tactic="${tactic}"]`)
      await li.waitFor({ timeout: 120000 })
      assert.equal(await li.getAttribute('data-code'), code)
      await waitForText(li, `[${code}] ${reason}`)
      assert.equal(await li.locator('button').count(), 0, 'a rejected move has no Insert button')
      assert.equal(await panel.locator(`button[data-tactic="${tactic}"]`).count(), 0)
      const opacity = Number(await li.evaluate(e => getComputedStyle(e).opacity))
      assert.ok(opacity < 1, `greyed out (opacity ${opacity})`)
      const nEdits = ed.edits.length
      await li.click()
      await li.locator('code').first().click()
      await new Promise(r => setTimeout(r, 500))
      assert.equal(ed.edits.length, nEdits, 'clicking a rejected move edits nothing')
      assert.equal(rj.text, rjOrig, 'the source is unchanged')
      log(`✓ greyed out, no Insert: ${tactic}  [${code}] ${reason}`)
    }
    await rejectedMove('diagram? [HopfObj', '(ε ⊗ₘ ε)', () => selectSet('lhs', [1, 3, 4]),
      'diagram_rw lhs [HopfObj.antipode_left A] at {1, 3, 4}', 'type/port',
      '`HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1, found wire 2')
    // the checked move is still offered next to it
    await panel.locator('button[data-tactic="diagram_rw lhs [HopfObj.antipode_right A]"]').waitFor({ timeout: 120000 })
    await page.screenshot({ path: join(outDir, 'rejected-r6.png'), fullPage: true })
    await rejectedMove('diagram? [Symmetric', 'β_ (𝟙_ C) X', () => select('lhs', 1, 2),
      'diagram_rw lhs [SymmetricCategory.symmetry X (𝟙_ C)] at 1 2', 'rule/unlicensed',
      '`SymmetricCategory.symmetry X (𝟙_ C)` requires `SymmetricCategory C`, which `BraidedCategory C` does not provide')
    await rejectedMove('diagram? [ModObj', 'αₗ A A M', () => select('rhs', 3, 4),
      'action_rw rhs [ModObj.assoc_flip M] at 3 4', 'select/no-match',
      'layers 3..4 do not match the source of `ModObj.assoc_flip M`: layer 3, `A ⊴ₗ γ`, acts with `A` on the strand, where the source needs `B`')
    await page.screenshot({ path: join(outDir, 'rejected-r4.png'), fullPage: true })
    assert.deepEqual(lean.errors(rj.uri), [], 'the fixture still elaborates')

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
/** Poll `get` (bounded) until its value deep-equals `expected`, then assert it: for reads of
state that the InfoView renders asynchronously (each slice is fetched on its own). */
async function eventually(get, expected, what, timeout = 120000) {
  const t0 = Date.now()
  let v = await get()
  while (!isDeepStrictEqual(v, expected) && Date.now() - t0 < timeout) {
    await new Promise(r => setTimeout(r, 100))
    v = await get()
  }
  assert.deepEqual(v, expected, what)
}
async function waitForText(loc, text, timeout = 120000) {
  const t0 = Date.now()
  while (!((await loc.textContent()) ?? '').includes(text)) {
    if (Date.now() - t0 > timeout) throw new Error(`timeout waiting for text '${text}'`)
    await new Promise(r => setTimeout(r, 100))
  }
}

main().catch(e => { console.error('FAILED:', e); process.exitCode = 1 })
