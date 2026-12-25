// U0 protocol harness: drives the diagram editor RPCs through a real `lake serve`, exactly as the
// InfoView panel does (getWidgets → rpcScene → rpcSuggest → rpcPrepareEdit → apply edit →
// didChange), and checks stale-document refusal, undo, and that the edited files equal the
// committed headless replay files `Tests/Widget/Replay*.lean`.
//
//   node test/protocol.mjs            # check
//   node test/protocol.mjs --update   # rewrite Tests/Widget/Replay*.lean from the run
import { readFileSync, writeFileSync, mkdirSync, chmodSync, accessSync, constants as fsc } from 'node:fs'
import { fileURLToPath, pathToFileURL } from 'node:url'
import { dirname, join } from 'node:path'
import assert from 'node:assert/strict'
import { LeanServer, applyEdits, positionOf } from './lsp.mjs'
import { readingCopy, READ_R1, READ_R3 } from './reading.mjs'
import { buildBuffers, pickPoint, idToRgba, rgbaToId } from '../src/geom.ts'
import { fitLabel, labelColumns, MAX_LABEL_COLUMNS } from '../src/scene.ts'

const here = dirname(fileURLToPath(import.meta.url))
const pkg = join(here, '..', '..')
const update = process.argv.includes('--update')
const NS = 'Diagram.Widget.'
const P = 3

const log = (...a) => console.log('  ', ...a)

/** One editor document, with the client-side state the panel would keep. */
class Doc {
  constructor(lean, file) {
    this.lean = lean; this.path = file
    this.uri = pathToFileURL(file).href
    this.text = readFileSync(file, 'utf8'); this.version = 1
  }
  async open() { await this.lean.open(this.uri, this.text, this.version); this.session = await this.lean.rpcConnect(this.uri) }
  async setText(t) { this.text = t; this.version++; await this.lean.change(this.uri, this.version, t) }
  call(pos, method, params) { return this.lean.rpcCall(this.uri, this.session, pos, method, params) }
  /** What the InfoView computes for the cursor at `needle`: panel widgets and goals. */
  async panelAt(needle) {
    const pos = positionOf(this.text, needle)
    pos.character += 1
    const ws = await this.call(pos, 'Lean.Widget.getWidgets', pos)
    const w = ws.widgets.find(w => w.id === 'Diagram.Widget.DiagramPanel')
    assert.ok(w, `no DiagramPanel widget at ${needle}`)
    const g = await this.call(pos, 'Lean.Widget.getInteractiveGoals', { textDocument: { uri: this.uri }, position: pos })
    return { pos, marker: w.props.marker, block: w.props.block, goals: g?.goals ?? [] }
  }
  async scene(panel) {
    const s = await this.call(panel.pos, NS + 'rpcScene', {
      protocol: P, goals: panel.goals, marker: panel.marker, ...(panel.block ? { block: true } : {}),
    })
    assert.equal(s.schema, 'diagram.scene'); assert.equal(s.version, 2); assert.equal(s.protocol, P)
    assert.ok(typeof s.snapshot === 'string' && s.snapshot.length > 0, 'the scene carries a snapshot token')
    return s
  }
  /** Select (`[side, i, j]` for layers `i..j`, or a `Selection` object), pick the candidate with
   * tactic text `tactic` (with `block`: whose block step is `tactic`), and accept it. */
  async step(sel, tactic, block = false) {
    const panel = await this.panelAt('diagram?')
    const scene = await this.scene(panel)
    const g = scene.goals[0]
    const selection = Array.isArray(sel)
      ? { side: sel[0], layers: Array.from({ length: sel[2] - sel[1] + 1 }, (_, k) => sel[1] + k) }
      : sel
    const r = await this.call(panel.pos, NS + 'rpcSuggest', {
      protocol: P, goalIndex: 0, snapshot: scene.snapshot,
      selection,
    })
    const text = c => block ? c.block : c.result.tactic
    const c = r.candidates.find(c => text(c) === tactic)
    assert.ok(c, `no candidate '${tactic}' for ${sel}; got ${JSON.stringify(r.candidates.map(text))}`)
    const pe = await this.call(panel.pos, NS + 'rpcPrepareEdit', {
      protocol: P, snapshot: scene.snapshot, docVersion: scene.docVersion, goalIndex: 0, action: c.action,
    })
    assert.equal(pe.tactic, tactic)
    assert.equal(pe.edit.textDocument.version, this.version, 'edit is versioned with the current document')
    await this.setText(applyEdits(this.text, pe.edit.edits))
    log(`✓ ${JSON.stringify(sel)} → ${tactic}  (${r.candidates.length} checked candidate(s))`)
    return { panel, scene, pe, action: c.action }
  }
}

/** Every refusal is coded, `diagram [code]: message` (docs/Conventions.md §9); with `code`, it is
 * that code. */
async function expectReject(p, what, code) {
  try { await p } catch (e) {
    const m = /^(?:diagram|action) \[([A-Za-z0-9/-]+)\]/.exec(e.message)
    assert.ok(m, `the refusal of ${what} is not coded: ${e.message}`)
    if (code) assert.equal(m[1], code, `the refusal of ${what}: ${e.message}`)
    log(`✓ refused ${what}: ${e.message.slice(0, 160)}`)
    return e
  }
  assert.fail(`expected the server to refuse ${what}`)
}

/** The replay file: the edited text without the editor-only import. */
function replayText(doc, name) {
  const body = doc.text.split('\n').filter(l => !l.includes('-- editor only')).join('\n')
  return `-- GENERATED by widget/test/protocol.mjs from widget/test/fixtures/${name}.lean: the steps were\n` +
    `-- inserted by the diagram editor RPCs.  Headless replay: \`lake build Tests.Widget.Replay${name}\`.\n` + body
}

async function checkReplay(lean, doc, name) {
  const out = join(pkg, 'Tests', 'Widget', `Replay${name}.lean`)
  const want = replayText(doc, name)
  if (update) writeFileSync(out, want)
  assert.equal(readFileSync(out, 'utf8'), want, `${out} differs from the edited document (run with --update)`)
  // and the replay elaborates without errors in the server too
  const rd = new Doc(lean, out)
  await rd.open()
  assert.deepEqual(lean.errors(rd.uri), [], `replay ${name} has errors`)
  assert.ok(!rd.text.includes('diagram?') && !rd.text.includes('Diagram.Widget'), 'replay mentions the editor')
  log(`✓ Replay${name}.lean equals the edited document and elaborates without the widget`)
}

async function r3(lean) {
  console.log('R3 left branch (monoidal)')
  const doc = new Doc(lean, join(here, 'fixtures', 'R3.lean'))
  await doc.open()

  // the scene of the original goal
  const p0 = await doc.panelAt('diagram?')
  const s0 = await doc.scene(p0)
  assert.equal(s0.goals.length, 1)
  assert.deepEqual(s0.goals[0].sides[0].layers.map(l => l.label), ['Δ', 'f', '𝒮', 'f', 'μ'])
  assert.deepEqual(s0.palette, ['IsComonHom.hom_comul f', 'HopfObj.antipode_left B', 'IsComonHom.hom_counit f'])
  log('✓ scene v2:', s0.goals[0].goal)

  // stale document: the user types (a comment) after the scene was computed
  const action = { kind: 'exchange', side: 'lhs', i: 3, j: 3, rule: 0, symm: false }
  const orig = doc.text
  await doc.setText(orig.replace('namespace Diagram', '-- typing…\nnamespace Diagram'))
  await expectReject(doc.call(p0.pos, NS + 'rpcPrepareEdit', {
    protocol: P, docVersion: s0.docVersion, goalIndex: 0,
    snapshot: s0.snapshot, action,
  }), 'a stale document version', 'edit/stale-version')
  // the same token with the current version: the token itself is stale
  await expectReject(doc.call(p0.pos, NS + 'rpcPrepareEdit', {
    protocol: P, docVersion: doc.version, goalIndex: 0, snapshot: s0.snapshot, action,
  }), 'a token of an older version', 'edit/stale-version')
  await doc.setText(orig)
  // wrong protocol, unknown token, a move that does not check, a palette index out of range
  const p1 = await doc.panelAt('diagram?'); const s1 = await doc.scene(p1)
  const base = { protocol: P, docVersion: s1.docVersion, goalIndex: 0, snapshot: s1.snapshot }
  await expectReject(doc.call(p1.pos, NS + 'rpcPrepareEdit', { ...base, protocol: 99, action }), 'protocol 99', 'decode/version')
  await expectReject(doc.call(p1.pos, NS + 'rpcPrepareEdit', { ...base, snapshot: 'beef', action }), 'an unknown token', 'select/stale')
  await expectReject(doc.call(p1.pos, NS + 'rpcPrepareEdit', { ...base, action: { ...action, i: 1, j: 1 } }), 'an exchange of dependent layers')
  await expectReject(doc.call(p1.pos, NS + 'rpcPrepareEdit', { ...base, action: { ...action, kind: 'rewrite', i: 1, j: 3, rule: 9 } }), 'palette index 9')
  await expectReject(doc.call(p1.pos, NS + 'rpcScene', { protocol: P, goals: p1.goals, marker: { start: { line: 0, character: 0 }, end: { line: 0, character: 6 } } }),
    'a marker range without the marker', 'edit/out-of-range')
  assert.equal(doc.text, orig, 'refusals leave the source intact')

  await doc.step(['lhs', 3, 3], 'diagram_exchange lhs at 3')
  // undo through the server (checked against the inserted text), then redo
  const before = doc.text
  const st = await doc.step(['lhs', 1, 3], 'diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3')
  const pos = positionOf(doc.text, 'diagram?')
  const undo = await doc.call(pos, NS + 'rpcPrepareUndo', { protocol: P, insertedRange: st.pe.insertedRange, insertedText: st.pe.insertedText })
  assert.equal(undo.textDocument.version, doc.version)
  const afterStep = doc.text
  await doc.setText(applyEdits(doc.text, undo.edits))
  assert.equal(doc.text, before, 'undo restores the text exactly')
  log('✓ undo restored the previous text')
  // undo is refused once the inserted line was edited by hand
  await doc.setText(afterStep.replace('at 1 3', 'at 1  3'))
  await expectReject(doc.call(pos, NS + 'rpcPrepareUndo', { protocol: P, insertedRange: st.pe.insertedRange, insertedText: st.pe.insertedText }), 'undo after a manual change')
  await doc.setText(before)
  await doc.step(['lhs', 1, 3], 'diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3')
  await doc.step(['lhs', 2, 4], 'diagram_rw lhs [HopfObj.antipode_left B] at 2 4')
  await doc.step(['lhs', 1, 2], 'diagram_rw lhs [IsComonHom.hom_counit f] at 1 2')
  await doc.step(['lhs', 1, 1], 'diagram_close')
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  await checkReplay(lean, doc, 'R3')
}

async function r4(lean) {
  console.log('R4 mul_smul (action strand)')
  const doc = new Doc(lean, join(here, 'fixtures', 'R4.lean'))
  await doc.open()
  const p0 = await doc.panelAt('diagram?')
  const s0 = await doc.scene(p0)
  const g = s0.goals[0]
  assert.equal(g.mode, 'action')
  for (const side of g.sides) for (const b of side.boundaries)
    assert.equal(side.wires.find(w => w.id === b[b.length - 1]).sort, 'D', 'the D-strand is rightmost')
  log('✓ scene v2 (action):', g.goal)
  await doc.step(['rhs', 3, 3], 'action_exchange rhs at 3')
  await doc.step(['rhs', 4, 5], 'action_rw rhs [ModObj.assoc_flip M] at 4 5')
  await doc.step(['rhs', 1, 5], 'action_collect rhs at 1 5')
  await doc.step(['lhs', 1, 2], 'action_collect lhs at 1 2')
  // inside the scalar region: its sub-diagram, with its own layer numbers
  const s1 = await doc.scene(await doc.panelAt('diagram?'))
  const sc = s1.goals[0].sides[0].scalars
  assert.deepEqual(sc.map(v => [v.layer, v.diagram.layers.map(l => l.label)]), [[1, ['μ', 'f']]])
  log('✓ scalar region of lhs layer 1 is the sub-diagram μ ; f')
  await doc.step({ side: 'lhs', layers: [1, 2], scalar: 1 }, 'action_scalar_rw lhs [IsMonHom.mul_hom f] at 1 1 2')
  await doc.step({ side: 'lhs', layers: [1], scalar: 1 }, 'action_scalar_exchange lhs at 1 1')
  await doc.step(['lhs', 1, 1], 'action_close')
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  await checkReplay(lean, doc, 'R4')
}

async function r3p(lean) {
  console.log('R3 left branch by named patterns (no layer numbers in the script)')
  const doc = new Doc(lean, join(here, 'fixtures', 'R3p.lean'))
  await doc.open()
  // a non-contiguous selection {Δ, f, f}: the rule's occurrence is exposed by exchanges
  await doc.step({ side: 'lhs', layers: [1, 2, 4] }, 'diagram_rw lhs [← IsComonHom.hom_comul f]')
  await doc.step(['lhs', 2, 4], 'diagram_rw lhs [HopfObj.antipode_left B]')
  await doc.step(['lhs', 1, 2], 'diagram_rw lhs [IsComonHom.hom_counit f]')
  await doc.step(['lhs', 1, 1], 'diagram_close')
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/ at \d/.test(doc.text.split('theorem')[1]), 'no positional ranges in the script')
  await checkReplay(lean, doc, 'R3p')
}

async function blockR3(lean) {
  console.log('R3 left branch inside a conventional block (block steps)')
  const doc = new Doc(lean, join(here, 'fixtures', 'BlockR3.lean'))
  await doc.open()
  const p0 = await doc.panelAt('diagram?')
  assert.equal(p0.block, true, 'the marker inside the block says so')
  const s0 = await doc.scene(p0)
  assert.deepEqual(s0.goals[0].sides[0].layers.map(l => l.label), ['Δ', 'f', '𝒮', 'f', 'μ'])
  // the candidates carry their block steps; `close` has none (the block ends with it)
  const r = await doc.call(p0.pos, NS + 'rpcSuggest', {
    protocol: P, goalIndex: 0, snapshot: s0.snapshot,
    selection: { side: 'lhs', layers: [3] },
  })
  const blocks = r.candidates.map(c => c.block).filter(b => b !== undefined && b !== null)
  assert.ok(blocks.includes('lhs exchange at 3..4'), JSON.stringify(blocks))
  await expectReject(doc.call(p0.pos, NS + 'rpcPrepareEdit', {
    protocol: P, docVersion: s0.docVersion, goalIndex: 0,
    snapshot: s0.snapshot, action: { kind: 'close', side: 'lhs', i: 0, j: 0, rule: 0, symm: false },
  }), '`close` as a block step')
  log('✓ candidates carry their block steps:', JSON.stringify(blocks))
  {
    // beside `apply ← r` the block offers `fold r` (the §8.4 sketch's form), checked as a step
    const rf = await doc.call(p0.pos, NS + 'rpcSuggest', {
      protocol: P, goalIndex: 0, snapshot: s0.snapshot,
      selection: { side: 'lhs', layers: [1, 2, 4] },
    })
    const bs = rf.candidates.map(c => c.block)
    assert.ok(bs.includes('lhs apply ← (IsComonHom.hom_comul f)') && bs.includes('lhs fold (IsComonHom.hom_comul f)'),
      JSON.stringify(bs))
    log('✓ `fold` beside `apply ←`:', JSON.stringify(bs))
  }
  await doc.step({ side: 'lhs', layers: [1, 2, 4] }, 'lhs apply ← (IsComonHom.hom_comul f)', true)
  await doc.step(['lhs', 2, 4], 'lhs apply (HopfObj.antipode_left B)', true)
  await doc.step(['lhs', 1, 2], 'lhs apply (IsComonHom.hom_counit f)', true)
  // the goal is now coherent: the user deletes the marker line, and the block's `close` checks
  await doc.setText(doc.text.replace(/\n *diagram\? \[[^\n]*/, ''))
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/ at \d/.test(doc.text.split('theorem')[1]), 'no positional ranges in the script')
  await checkReplay(lean, doc, 'BlockR3')
}

async function blockR4(lean) {
  console.log('R4 as conventional blocks in action mode (action block steps)')
  const doc = new Doc(lean, join(here, 'fixtures', 'BlockR4.lean'))
  await doc.open()
  const dropMarker = async () => {
    await doc.setText(doc.text.replace(/\n *diagram\? \[[^\n]*/, ''))
  }
  // one_smul: the marker inside an action block offers action-mode block steps
  const p0 = await doc.panelAt('diagram?')
  assert.equal(p0.block, true, 'the marker inside the block says so')
  const s0 = await doc.scene(p0)
  assert.equal(s0.goals[0].mode, 'action')
  const r = await doc.call(p0.pos, NS + 'rpcSuggest', {
    protocol: P, goalIndex: 0, snapshot: s0.snapshot,
    selection: { side: 'lhs', layers: [1, 2] },
  })
  const blocks = r.candidates.map(c => c.block).filter(b => b !== undefined && b !== null)
  assert.deepEqual(blocks, ['lhs collect scalars'], JSON.stringify(r.candidates.map(c => [c.result.tactic, c.block])))
  // `close` and a move whose tactic line does not check are refused as block steps
  const base = { protocol: P, docVersion: s0.docVersion, goalIndex: 0,
                 snapshot: s0.snapshot }
  await expectReject(doc.call(p0.pos, NS + 'rpcPrepareEdit', {
    ...base, action: { kind: 'close', side: 'lhs', i: 0, j: 0, rule: 0, symm: false } }), '`close` as a block step')
  await expectReject(doc.call(p0.pos, NS + 'rpcPrepareEdit', {
    ...base, action: { kind: 'exchange', side: 'lhs', i: 1, j: 1, rule: 0, symm: false } }), 'an exchange of dependent layers')
  log('✓ lhs layers 1..2 offer the block step', blocks[0])
  await doc.step(['lhs', 1, 2], 'lhs collect scalars', true)
  await doc.step({ side: 'lhs', layers: [1, 2], scalar: 1 }, 'lhs apply (IsMonHom.one_hom f) under action', true)
  await doc.step(['lhs', 1, 2], 'lhs apply (ModObj.one_smul M)', true)
  await dropMarker()
  // mul_smul
  await doc.step(['rhs', 3, 3], 'rhs exchange f past (A ⊴ₗ γ)', true)
  await doc.step(['rhs', 4, 5], 'rhs apply (ModObj.assoc_flip M)', true)
  await doc.step(['lhs', 1, 2], 'lhs collect scalars', true)
  await doc.step({ side: 'lhs', layers: [1, 2], scalar: 1 }, 'lhs apply (IsMonHom.mul_hom f) under action', true)
  await doc.step({ side: 'lhs', layers: [1], scalar: 1 }, 'lhs exchange under action', true)
  await dropMarker()
  // scalarRestriction_hom, under the pending instances
  await doc.step(['rhs', 1, 1], 'rhs exchange f past (A ⊴ₗ g)', true)
  await doc.step(['rhs', 2, 3], 'rhs apply ← (IsModHom.smul_hom (A := B) (f := g))', true)
  await dropMarker()
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/ at \d/.test(doc.text.split('theorem one_smul')[1]), 'no positional ranges in the script')
  await checkReplay(lean, doc, 'BlockR4')
  // the demo file: the marker before the first step of `mul_smul`'s block offers its block step
  const demo = new Doc(lean, join(pkg, 'Tests', 'Demos', 'EditBlockR4.lean'))
  await demo.open()
  assert.deepEqual(lean.errors(demo.uri), [], 'EditBlockR4 elaborates')
  const pd = await demo.panelAt('diagram? [ModObj')
  assert.equal(pd.block, true)
  const sd = await demo.scene(pd)
  const rd = await demo.call(pd.pos, NS + 'rpcSuggest', {
    protocol: P, goalIndex: 0, snapshot: sd.snapshot,
    selection: { side: 'rhs', layers: [3] },
  })
  // and the §8.4 sketch's `reassociate action`, a block step with no tactic line
  assert.deepEqual(rd.candidates.map(c => c.block), ['rhs exchange f past (A ⊴ₗ γ)', 'rhs reassociate action'])
  log('✓ EditBlockR4: rhs layer 3 offers the block steps', rd.candidates.map(c => c.block).join(', '))
}

/** R1 and two smaller goals rebuilt in conventional blocks from the panel alone, with the block
 * commands of PLAN §8.4: `insert` on a strand, `fold`, `whisker`, `insert_unit … #k`. */
async function blockR1(lean) {
  console.log('R1 inside a conventional block (insert, fold, whisker, insert_unit)')
  const doc = new Doc(lean, join(here, 'fixtures', 'BlockR1.lean'))
  await doc.open()
  const suggest = async (selection) => {
    const p = await doc.panelAt('diagram?')
    assert.equal(p.block, true, 'the marker inside the block says so')
    const s = await doc.scene(p)
    const r = await doc.call(p.pos, NS + 'rpcSuggest', {
      protocol: P, goalIndex: 0, snapshot: s.snapshot,
      selection,
    })
    return { p, s, r }
  }
  const strand = { side: 'lhs', layers: [], boundary: 1, wire: 0 }
  {
    const { p, s, r } = await suggest(strand)
    const inserts = r.candidates.filter(c => c.action.kind === 'insert').map(c => c.block)
    assert.equal(inserts[0], 'lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)',
      JSON.stringify(inserts))
    assert.equal(r.candidates.find(c => c.block === inserts[0]).result.tactic,
      'diagram_insert lhs [← Iso.hom_inv_id (β_ X (𝟙_ C))] at 1 wire 0', 'checked against its tactic line')
    assert.ok(!r.candidates.some(c => c.block === 'whisker'), 'no strand passes beside every layer')
    log('✓ the strand offers', inserts.length, 'insert steps, first', inserts[0])
    // the marker's unapplied `Iso.hom_inv_id` is a rejected near miss, explained and never inserted
    const rj = r.rejected.find(x => x.action.kind === 'insert')
    assert.ok(rj, JSON.stringify(r.rejected))
    assert.equal(rj.code, 'select/ambiguous')
    assert.equal(rj.block, 'lhs insert ← Iso.hom_inv_id below ((β_ X (𝟙_ C)).hom)')
    assert.equal(rj.message, '`← Iso.hom_inv_id` does not determine what to insert here: the wires do not fix its metavariables; supply its arguments explicitly')
    const before = doc.text
    await expectReject(doc.call(p.pos, NS + 'rpcPrepareEdit', {
      protocol: P, docVersion: s.docVersion, goalIndex: 0,
      snapshot: s.snapshot, action: rj.action,
    }), 'the rejected insertion')
    // `whisker` does not apply here: refused before anything is edited
    await expectReject(doc.call(p.pos, NS + 'rpcPrepareEdit', {
      protocol: P, docVersion: s.docVersion, goalIndex: 0,
      snapshot: s.snapshot,
      action: { kind: 'whisker', side: 'lhs', i: 0, j: 0, rule: 0, symm: false },
    }), '`whisker` with no outer strand')
    assert.equal(doc.text, before, 'the source is unchanged')
    log(`✓ [${rj.code}] ${rj.block}: ${rj.message}`)
  }
  await doc.step(strand, 'lhs insert ← (Iso.hom_inv_id (β_ X (𝟙_ C))) below ((β_ X (𝟙_ C)).hom)', true)
  {
    const { r } = await suggest({ side: 'lhs', layers: [1, 2] })
    const blocks = r.candidates.map(c => c.block)
    assert.ok(blocks.includes('lhs apply ← BraidedMonoidal.hexagon_forward'), JSON.stringify(blocks))
    log('✓ beside `apply ←` the panel offers `fold`:', blocks.filter(b => b?.includes('fold')).join(', '))
  }
  await doc.step(['lhs', 1, 2], 'lhs fold BraidedMonoidal.hexagon_forward', true)
  await doc.step(['lhs', 1, 1], 'lhs apply ← (BraidedCategory.braiding_naturality_right X (λ_ (𝟙_ C)).hom)', true)
  await doc.step(['lhs', 1, 2], 'lhs apply Iso.hom_inv_id', true)
  const dropMarker = async () => { await doc.setText(doc.text.replace(/\n *diagram\?[^\n]*/, '')) }
  await dropMarker()
  // whisker: the strand `X` passes beside every layer
  await doc.step(['lhs', 1, 1], 'whisker', true)
  await doc.step(['lhs', 1, 2], 'lhs apply MonoidObject.one_mul', true)
  await dropMarker()
  // insert_unit: four unit laws of `Bimonoid` fit above `S`; the fourth is the counit law
  {
    const { r } = await suggest({ side: 'lhs', layers: [], boundary: 0, wire: 0 })
    const units = r.candidates.filter(c => c.action.kind === 'insertUnit').map(c => c.block)
    assert.deepEqual(units, [1, 2, 3, 4].map(k => `lhs insert_unit above (S) #${k}`))
    log('✓ insert_unit candidates:', units.join(', '))
  }
  await doc.step({ side: 'lhs', layers: [], boundary: 0, wire: 0 }, 'lhs insert_unit above (S) #4', true)
  await dropMarker()
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/ at \d/.test(doc.text.split('theorem')[1]), 'no positional ranges in the script')
  await checkReplay(lean, doc, 'BlockR1')
}

async function reader(lean) {
  console.log('Reading existing proofs (verbatim Mathlib source, read-only)')
  // R1: the calc chain of braiding_leftUnitor_aux₂
  const c1 = readingCopy(...READ_R1)
  assert.ok(c1.body.includes('theorem braiding_leftUnitor_aux₂'), 'the pinned R1 source moved')
  const d1 = new Doc(lean, c1.file)
  await d1.open()
  assert.deepEqual(lean.errors(d1.uri), [], 'the reading copy of R1 elaborates')
  const at = positionOf(d1.text, 'rw [braiding_leftUnitor_aux₁]')
  const v1 = await d1.call(at, NS + 'rpcProofSteps', { protocol: P, position: at })
  assert.equal(v1.schema, 'diagram.proof')
  const calc = v1.sections.find(s => s.kind === 'calc')
  assert.ok(calc, 'the calc chain is found')
  assert.equal(calc.steps.length, 7, 'seven calc steps')
  for (const st of calc.steps) {
    assert.ok(st.relation && !st.relation.error && st.relation.sides.every(sd => !sd.error), `calc step ${st.text}: ${JSON.stringify(st.relation)}`)
    assert.ok(st.relation.sides.every(sd => sd.structural && !sd.structural.error), 'with a literal view')
  }
  assert.equal(calc.steps.filter(s => s.current).length, 1, 'the cursor step is marked')
  assert.ok(calc.steps[3].current)
  // structural-only steps: the first (inserting α ≫ α⁻¹) changes no canonical layer
  assert.ok(calc.steps[0].structuralOnly, 'step 1 is structural only')
  assert.ok(!calc.steps[4].structuralOnly, 'step 5 (naturality) is not')
  const inner = v1.sections.find(s => s.kind === 'tactics')
  assert.ok(inner && inner.steps.length === 1 && inner.steps[0].before.length === 1 && inner.steps[0].after.length === 0)
  log(`✓ R1 calc chain: ${calc.steps.length} steps, structural-only: ${calc.steps.map(s => s.structuralOnly ? 'S' : '·').join('')}`)
  // R3: the slice_lhs proof of hom_antipode
  const c3 = readingCopy(...READ_R3)
  assert.ok(c3.body.includes('theorem hom_antipode'), 'the pinned R3 source moved')
  const d3 = new Doc(lean, c3.file)
  await d3.open()
  assert.deepEqual(lean.errors(d3.uri), [], 'the reading copy of R3 elaborates')
  const at3 = positionOf(d3.text, 'rw [antipode_left]')
  const v3 = await d3.call(at3, NS + 'rpcProofSteps', { protocol: P, position: at3 })
  const branch = v3.sections.find(s => s.kind === 'tactics' && s.steps.length === 6)
  assert.ok(branch, `the first branch has 6 steps: ${JSON.stringify(v3.sections.map(s => [s.kind, s.steps.length]))}`)
  for (const st of branch.steps) {
    assert.ok(!st.error && st.before.length === 1, `step ${st.text}`)
    assert.ok(st.before[0].sides.every(sd => !sd.error), `before ${st.text}: ${JSON.stringify(st.before[0])}`)
  }
  const sl = branch.steps.filter(s => s.text.startsWith('slice_lhs'))
  assert.equal(sl.length, 5)
  assert.ok(branch.steps[4].current, 'the cursor is in `slice_lhs 2 4`')
  // the last slice closes the branch's goal up to ... the after-goal of each slice is shown
  const lbl = st => st.before[0].sides[0].layers.map(l => l.label).join(' ')
  log(`✓ R3 branch: ${branch.steps.map(s => s.text.split(' =>')[0]).join(' | ')}`)
  log(`  before slice 1..2 [← hom_comul]: ${lbl(sl[2])}; after: ${sl[2].after[0].sides[0].layers.map(l => l.label).join(' ')}`)
  assert.deepEqual(readFileSync(join(pkg, '.lake', 'packages', 'mathlib', READ_R3[1]), 'utf8').split('\n').slice(84, 114).join('\n'), c3.body, 'source untouched')
}

/** What docs/ClickThrough.md tells Kim to click in Tests/Demos/{Read,Edit}*.lean, and what it says
 * should appear: the marker's goal and layers, the offered steps for each selection (and the
 * refused swapped antipode port), and the reader's steps at each cursor. */
async function demos(lean) {
  console.log('The judging-demo click-through (docs/ClickThrough.md)')
  const demo = name => join(pkg, 'Tests', 'Demos', `${name}.lean`)
  const docs = {}
  const offers = async (name, needle, layers, side = 'lhs') => {
    let doc = docs[name]
    if (!doc) {
      doc = docs[name] = new Doc(lean, demo(name))
      await doc.open()
      assert.deepEqual(lean.errors(doc.uri), [], `${name} elaborates`)
    }
    const p = await doc.panelAt(needle)
    const s = await doc.scene(p)
    const g = s.goals[0]
    const r = await doc.call(p.pos, NS + 'rpcSuggest', {
      protocol: P, goalIndex: 0, snapshot: s.snapshot,
      selection: { side, layers },
    })
    return { doc, p, g, labels: g.sides.map(sd => sd.layers.map(l => l.label)),
             tactics: r.candidates.map(c => c.result.tactic), blocks: r.candidates.map(c => c.block),
             rejected: r.rejected ?? [] }
  }
  /** The rejected move whose line mentions `rule`: its code and message, as the panel shows them
   * (greyed out, with no Insert button). */
  const rejectedFor = (o, rule, code, message) => {
    const rj = o.rejected.find(x => x.tactic.includes(rule))
    assert.ok(rj, `no rejected ${rule}: ${JSON.stringify(o.rejected)}`)
    assert.equal(rj.code, code, JSON.stringify(rj))
    assert.equal(rj.message, message)
    log(`✓ rejected [${rj.code}] ${(o.p.block && rj.block) || rj.tactic}: ${rj.message}`)
    return rj
  }
  // R3, tactic marker: select Δ, 𝒮, μ (layers 2..4)
  const e3 = await offers('EditR3', 'diagram? [HopfObj', [2, 3, 4])
  assert.equal(e3.g.goal, 'f ≫ Δ ≫ 𝒮 ▷ B ≫ μ = ε ≫ η')
  assert.deepEqual(e3.labels[0], ['f', 'Δ', '𝒮', 'μ'])
  assert.equal(e3.tactics[0], 'diagram_rw lhs [HopfObj.antipode_left B]')
  assert.ok(!e3.tactics.some(t => t.includes('antipode_right')), 'the swapped port is not offered')
  log('✓ EditR3: layers 2..4 offer', e3.tactics[0], '(not antipode_right)')
  rejectedFor(e3, 'antipode_right', 'type/port', '`HopfObj.antipode_right B` expects port 1 of `𝒮` at wire 2, found wire 1')
  // R3, block marker: the same selection offers the block step
  const b3 = await offers('EditBlockR3', 'diagram? [HopfObj', [2, 3, 4])
  assert.equal(b3.p.block, true)
  assert.equal(b3.blocks[0], 'lhs apply (HopfObj.antipode_left B)')
  log('✓ EditBlockR3: layers 2..4 offer the block step', b3.blocks[0])
  // R4 mul_smul: the exchange is offered on the single rhs layer 3 (A ⊴ₗ γ), not on 3..4
  const e4 = await offers('EditR4', 'diagram? [ModObj', [3], 'rhs')
  assert.equal(e4.g.mode, 'action')
  assert.deepEqual(e4.labels[1], ['(αₗ A A M).hom', 'f', 'γ', 'f', 'γ'])
  assert.deepEqual(e4.tactics, ['action_exchange rhs at 3'])
  log('✓ EditR4: rhs layer 3 offers', e4.tactics[0])
  // R6 mul_antipode₂: ctrl-click Δ, 𝒮, μ (layers 1, 3, 4)
  const e6 = await offers('EditR6', 'diagram? [HopfObj', [1, 3, 4])
  assert.deepEqual(e6.labels[0], ['Δ', 'ε', '𝒮', 'μ'])
  assert.equal(e6.tactics[0], 'diagram_rw lhs [HopfObj.antipode_right A]')
  assert.ok(!e6.tactics.some(t => t.includes('antipode_left')), 'the swapped port is not offered')
  log('✓ EditR6: layers {1, 3, 4} offer', e6.tactics[0], '(not antipode_left)')
  rejectedFor(e6, 'antipode_left', 'type/port', '`HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1, found wire 2')
  // R7 antipode_comul₂, block marker: ctrl-click Δ, 𝒮, μ of `p₂ S q₁` (layers 3, 4, 6)
  const e7 = await offers('EditR7', 'diagram? [HopfObj', [3, 4, 6])
  assert.equal(e7.p.block, true)
  assert.deepEqual(e7.labels[0], ['Δ', 'Δ', 'Δ', '𝒮', '𝒮', 'μ', '(β_ A A).hom', 'μ'])
  assert.equal(e7.blocks[0], 'lhs apply (HopfObj.antipode_right A)')
  assert.ok(!e7.tactics.some(t => t.includes('antipode_left')), 'the swapped port is not offered')
  log('✓ EditR7: layers {3, 4, 6} offer the block step', e7.blocks[0], '(not antipode_left)')
  rejectedFor(e7, 'antipode_left', 'type/port', '`HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1, found wire 2')
  // braided module, the R5 pane: f (rhs layer 3) and the crossing (layer 5) offer the naturality
  // step; g (layer 2) and the crossing offer the other one
  const m5 = await offers('EditBraidedModule', 'diagram? [braiding', [3, 5], 'rhs')
  assert.equal(m5.p.block, true)
  assert.deepEqual(m5.labels[1], ['f', 'g', 'f', 'g', '(β_ W Y).hom', 'μ', 'μ'])
  assert.equal(m5.blocks[0], 'rhs apply braiding_naturality_right')
  const m5g = await offers('EditBraidedModule', 'diagram? [braiding', [2, 5], 'rhs')
  assert.equal(m5g.blocks[0], 'rhs apply braiding_naturality_left')
  log('✓ EditBraidedModule (R5 pane): rhs {3, 5} offer', m5.blocks[0], '; {2, 5} offer', m5g.blocks[0])
  // braided module, the action pane: the action goal; assoc_flip is offered as a tactic on 4..5
  const ma = await offers('EditBraidedModule', 'diagram? [ModObj', [4, 5], 'rhs')
  assert.equal(ma.g.mode, 'action')
  assert.deepEqual(ma.labels[0], ['μ', 'f ⊗ₘ g', 'γ'])
  assert.deepEqual(ma.labels[1], ['(αₗ (A ⊗ B) (A ⊗ B) X).hom', 'f ⊗ₘ g', 'f ⊗ₘ g', 'γ', 'γ'])
  assert.equal(ma.tactics[0], 'action_rw rhs [ModObj.assoc_flip X] at 4 5')
  // the marker is a step of an action block: the panel offers the block step
  assert.equal(ma.p.block, true)
  assert.equal(ma.blocks[0], 'rhs apply (ModObj.assoc_flip X)')
  log('✓ EditBraidedModule (action pane): rhs 4..5 offer', ma.tactics[0], 'as the block step', ma.blocks[0])
  // the typed invalid edits (swapped antipode ports; a law before its exchange): coded errors at
  // the typed line, and the panel's file is otherwise unchanged
  const invalid = async ({ doc }, line, typed, want) => {
    const orig = doc.text
    const k = orig.indexOf(line, orig.indexOf('-- EDIT'))
    assert.ok(k >= 0, `no line ${line}`)
    await doc.setText(orig.slice(0, k) + typed + orig.slice(k + line.length))
    // (the other error is the `#print axioms` check below, which now sees `sorryAx`)
    const errs = lean.errors(doc.uri).filter(e => !e.message.includes('#guard_msgs'))
    assert.equal(errs.length, 1, JSON.stringify(errs.map(e => e.message)))
    assert.equal(errs[0].range.start.line, positionOf(doc.text, typed).line, 'the error is at the typed line')
    const msg = errs[0].message.replace(/\s+/g, ' ')
    assert.ok(msg.includes(want), msg)
    await doc.setText(orig)
    log(`✓ typed \`${typed}\`: ${msg}`)
  }
  await invalid(e3, 'diagram_contract_antipode', 'diagram_rw lhs [HopfObj.antipode_right B]',
    'diagram: no occurrence of Δ ≫ B ◁ 𝒮 ≫ μ that can be exposed by exchanges of independent layers')
  await invalid(b3, 'lhs apply (HopfObj.antipode_left B)', 'lhs apply (HopfObj.antipode_right B)',
    'diagram [select/no-match]')
  await invalid(e4, 'action_exchange rhs at 3', 'action_rw rhs [ModObj.assoc_flip M] at 3 4',
    'do not match')
  await invalid(e6, 'diagram_contract_antipode', 'diagram_rw lhs [HopfObj.antipode_left A]',
    'diagram: no occurrence of Δ ≫ 𝒮 ▷ A ≫ μ that can be exposed by exchanges of independent layers')
  await invalid(e7, 'lhs apply (HopfObj.antipode_right A)                       -- p₂',
    'lhs apply (HopfObj.antipode_left A)                        -- p₂',
    'diagram [select/no-match]: no occurrence of the source of (HopfObj.antipode_left A) on lhs')
  await invalid(m5, 'rhs apply braiding_naturality_right', 'rhs apply braiding_inv_naturality_right',
    'diagram [select/no-match]')
  // the reader: the section and step at each cursor
  const reads = [['ReadR3', 'rw [← IsComonHom.hom_comul f]', 6, 'slice_lhs 1 2'],
                 ['ReadR4', 'slice_rhs 2 3 => rw [action_exchange]', 6, 'slice_rhs 2 3'],
                 ['ReadR6', 'rw [← BraidedCategory.hexagon_forward]', 34, 'slice_lhs 5 7'],
                 ['ReadR7', 'rw [← BraidedCategory.hexagon_reverse_assoc', 18, 'slice_lhs 6 10']]
  for (const [name, needle, n, cur] of reads) {
    const doc = new Doc(lean, demo(name))
    await doc.open()
    assert.deepEqual(lean.errors(doc.uri), [], `${name} elaborates`)
    const at = positionOf(doc.text, needle); at.character += 1
    const v = await doc.call(at, NS + 'rpcProofSteps', { protocol: P, position: at })
    const sec = v.sections[0]
    assert.equal(sec.steps.length, n, `${name}: ${sec.steps.length} steps`)
    const st = sec.steps.find(s => s.current)
    assert.ok(st.text.startsWith(cur), `${name}: the cursor step is ${st.text}`)
    assert.ok(!st.structuralOnly && !st.error && st.before.length === 1 && st.after.length === 1)
    log(`✓ ${name}: ${n} steps, the cursor step \`${cur} …\` with its goals before and after`)
  }
}

/** The reader's replacement of a block by a checked diagram-tactic script, applied to the
 * downstream reading copy (never to the Mathlib original), which must then elaborate. */
async function replace(lean) {
  console.log('Replacing a block of an existing proof by a diagram-tactic script')
  const c3 = readingCopy(...READ_R3)
  const d3 = new Doc(lean, c3.file)
  await d3.open()
  assert.deepEqual(lean.errors(d3.uri), [], 'the reading copy of R3 elaborates')
  const at3 = positionOf(d3.text, 'rw [antipode_left]')
  const v3 = await d3.call(at3, NS + 'rpcProofSteps', { protocol: P, position: at3 })
  const k = v3.sections.findIndex(s => s.kind === 'tactics' && s.steps.length === 6)
  assert.ok(k >= 0, 'the first branch')
  const t0 = Date.now()
  // the reader's token is bound to the document version: after an edit it is refused
  {
    const typed = d3.text + '\n-- typing\n'
    const orig3 = d3.text
    await d3.setText(typed)
    await expectReject(d3.call(at3, NS + 'rpcReplaceBlock', { protocol: P, snapshot: v3.snapshot, section: k, fromStep: 0 }),
      'a replacement from a reader view of an older version', 'edit/stale-version')
    await expectReject(d3.call(at3, NS + 'rpcReplaceBlock', { protocol: P, snapshot: 'nonsense', section: k, fromStep: 0 }),
      'a replacement with an unknown token', 'select/stale')
    assert.equal(d3.text, typed, 'nothing was edited')
    await d3.setText(orig3)
  }
  const v3b = await d3.call(at3, NS + 'rpcProofSteps', { protocol: P, position: at3 })
  const r = await d3.call(at3, NS + 'rpcReplaceBlock', { protocol: P, snapshot: v3b.snapshot, section: k, fromStep: 0 })
  const ms = Date.now() - t0
  assert.equal(r.schema, 'diagram.replace')
  assert.ok(r.ok, `replacement: ${r.error}`)
  log(`✓ R3 branch (${ms} ms): ${r.script.join(' | ')}`)
  for (const st of r.steps) log(`    ${st.original}  ↦  ${st.lines.length ? st.lines.join('; ') : '(structural only: dropped)'}`)
  assert.equal(r.script[r.script.length - 1], 'diagram_close')
  assert.ok(r.script.every(l => !/slice|at \d/.test(l) || l.startsWith('diagram_exchange')), 'named patterns, no slice ranges')
  assert.equal(r.edit.textDocument.version, d3.version, 'a versioned edit')
  // apply it to the reading copy: the downstream file must still elaborate, with no errors
  await d3.setText(applyEdits(d3.text, r.edit.edits))
  assert.deepEqual(lean.errors(d3.uri), [], 'the reading copy elaborates with the replacement')
  const after = d3.text.split('\n').slice(0, 40).join('\n')
  assert.ok(after.includes(r.script.join('\n    ')), 'the script is in the copy')
  const golden = join(here, 'fixtures', 'ReplaceR3.txt')
  if (update) writeFileSync(golden, r.newText + '\n')
  assert.equal(r.newText + '\n', readFileSync(golden, 'utf8'), 'the replacement equals fixtures/ReplaceR3.txt')
  log('✓ applied to the reading copy: it elaborates without errors; equal to fixtures/ReplaceR3.txt')
  // R1: the calc chain of braiding_leftUnitor_aux₂
  const c1 = readingCopy(...READ_R1)
  const d1 = new Doc(lean, c1.file)
  await d1.open()
  const at = positionOf(d1.text, 'rw [braiding_leftUnitor_aux₁]')
  const v1 = await d1.call(at, NS + 'rpcProofSteps', { protocol: P, position: at })
  const kc = v1.sections.findIndex(s => s.kind === 'calc')
  const t1 = Date.now()
  const r1 = await d1.call(at, NS + 'rpcReplaceBlock', { protocol: P, snapshot: v1.snapshot, section: kc, fromStep: 0 })
  log(`  R1 calc chain (${Date.now() - t1} ms): ${r1.ok ? r1.script.join(' | ') : 'refused: ' + r1.error}`)
  // U4: the chain's bare `simp` inserts `β ≫ β⁻¹`; the search now tries one insertion per step
  assert.ok(r1.ok, `R1 replacement: ${r1.error}`)
  assert.ok(r1.script.some(l => l.startsWith('diagram_insert lhs [← Iso.hom_inv_id')), 'R1 inserts the inverse pair')
  await d1.setText(applyEdits(d1.text, r1.edit.edits))
  assert.deepEqual(lean.errors(d1.uri), [], 'the R1 copy elaborates with the replacement')
  log('✓ R1 replacement applied to the reading copy: it elaborates without errors')
  const golden1 = join(here, 'fixtures', 'ReplaceR1.txt')
  if (update) writeFileSync(golden1, r1.newText + '\n')
  assert.equal(r1.newText + '\n', readFileSync(golden1, 'utf8'), 'the replacement equals fixtures/ReplaceR1.txt')
  // the replaced copy without the widget, as a file for the headless replay (`scripts/replay.sh`)
  const out1 = join(pkg, 'Tests', 'Widget', 'InsertReplayR1.lean')
  const want1 = replayR1Text(d1.text)
  if (update) writeFileSync(out1, want1)
  assert.equal(readFileSync(out1, 'utf8'), want1, `${out1} differs from the replaced reading copy (run with --update)`)
  const rd1 = new Doc(lean, out1)
  await rd1.open()
  assert.deepEqual(lean.errors(rd1.uri), [], 'InsertReplayR1.lean has errors')
  log('✓ equal to fixtures/ReplaceR1.txt; Tests/Widget/InsertReplayR1.lean elaborates')
}

/** The R1 reading copy with its replaced `calc` chain, as a widget-free replay file. */
function replayR1Text(text) {
  const body = text.split('\n')
  const from = body.findIndex(l => l.startsWith('-- verbatim:'))
  const to = body.findIndex(l => l.startsWith('end Diagram.Read.R1'))
  return [
    '-- GENERATED by widget/test/protocol.mjs: the R1 reading copy (`test/reading.mjs`) with the proof',
    "-- reader's replacement of the `calc` chain of `braiding_leftUnitor_aux₂` applied (U4: the chain",
    '-- inserts an inverse pair).  Headless replay: `../scripts/replay.sh Tests/Widget/InsertReplayR1.lean`.',
    'import Mathlib.CategoryTheory.Monoidal.Braided.Basic',
    'import Diagram.Tactic.Braided',
    'import Diagram.Tactic.Select',
    'import Diagram.Tactic.Template.Mathlib',
    'open CategoryTheory Category MonoidalCategory BraidedCategory',
    'namespace Diagram.Tests.Widget.InsertReplayR1',
    'universe v₁ u₁',
    'variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]',
    ...body.slice(from, to),
    'end Diagram.Tests.Widget.InsertReplayR1',
    '',
  ].join('\n')
}

async function r1(lean) {
  console.log('R1 intermediate goals (reading)')
  const doc = new Doc(lean, join(here, 'fixtures', 'R1.lean'))
  await doc.open()
  assert.deepEqual(lean.errors(doc.uri), [])
  for (let k = 1; k <= 5; k++) {
    const p = await doc.panelAt(`diagram? ${k === 5 ? '[' : `-- step ${k}`}`)
    const s = await doc.scene(p)
    const g = s.goals[0]
    assert.ok(!g.error && g.sides.every(sd => !sd.error), `step ${k}: ${JSON.stringify(g)}`)
    for (const sd of g.sides) assert.ok(sd.structural && !sd.structural.error, `step ${k}: literal view`)
    const lit = g.sides.map(sd => sd.structural.layers.map(l => l.kind === 'structural' ? `(${l.label})` : l.label).join(' ; '))
    log(`✓ step ${k}: ${g.sides.map(sd => sd.layers.map(l => l.label).join(' ; ')).join('  =  ')}`)
    log(`    with structure: ${lit.join('  =  ')}  [${g.sides.map(sd => sd.structural.wires.filter(w => w.sort === 'U').length)} unit wires]`)
  }
}

/** The shared adapter (scene → indexed buffers, PLAN §9.2 backend gate) on a real slice: pick
 * ids round-trip to points (and through an RGBA id buffer), the left-to-right order of every row
 * is kept, heights run from source to target, and drawn segments join positive strata. */
function checkBuffers(s, what) {
  const sl = s.slice, b = buildBuffers(sl)
  assert.equal(b.n, sl.points.length, what)
  for (let i = 0; i < b.n; i++) {
    assert.equal(pickPoint(b, b.ids[i]), i, `${what}: pick id ${b.ids[i]}`)
    const [r, g, bl] = idToRgba(b.ids[i]); assert.equal(rgbaToId(r, g, bl), b.ids[i])
  }
  assert.equal(pickPoint(b, 0), undefined); assert.equal(pickPoint(b, b.n + 1), undefined)
  const d = sl.dim
  for (let i = 0; i < b.n; i++) for (let j = 0; j < b.n; j++) {
    const p = sl.points[i].coord, q = sl.points[j].coord
    if (d >= 1 && p.slice(0, -1).join() === q.slice(0, -1).join() && p[d - 1] < q[d - 1])
      assert.ok(b.pos[3 * i] < b.pos[3 * j], `${what}: row order of ${p} and ${q}`)
  }
  if (d >= 2) for (let i = 0; i < b.n; i++) assert.equal(b.pos[3 * i + 1], sl.points[i].coord[0], `${what}: height`)
  for (let k = 0; k < b.lines.length; k++) assert.ok(b.codim[b.lines[k]] >= 1, `${what}: segment end in a region`)
  return b
}

/** The n-dimensional viewer: `#diagram_view` props hold a server reference; `rpcSlice` returns
 * actual slices, whose boundary slices equal the checked source and target (shown on their own). */
async function view(lean) {
  console.log('n-dimensional viewer (#diagram_view, rpcSlice)')
  const doc = new Doc(lean, join(here, 'fixtures', 'View.lean'))
  await doc.open()
  assert.deepEqual(lean.errors(doc.uri), [], 'the viewer fixture elaborates')
  const viewAt = async needle => {
    const pos = positionOf(doc.text, needle)
    pos.character += 1
    const ws = await doc.call(pos, 'Lean.Widget.getWidgets', pos)
    const w = ws.widgets.find(w => w.id === NS + 'DiagramView')
    assert.ok(w, `no DiagramView widget at ${needle}`)
    return { pos, props: w.props }
  }
  const slice = async (v, path, extra = {}) => {
    const s = await doc.call(v.pos, NS + 'rpcSlice', { protocol: P, view: v.props.view, path, ...extra })
    assert.equal(s.schema, 'diagram.nscene'); assert.equal(s.version, 1)
    assert.ok(!s.error, `slice ${path}: ${s.error}`)
    return s
  }
  // geometry without occurrences: equal slices have equal explosions
  const geom = s => JSON.stringify({ dim: s.slice.dim, pts: s.slice.points.map(p => [p.coord, p.gen, p.ori]), es: s.slice.edges })
  const hb = await viewAt('#diagram_view halfBraidCell')
  assert.equal(hb.props.dim, 3)
  const s0 = await slice(hb, [])
  assert.deepEqual(s0.axes.map(a => [a.dim, a.heights, a.events]), [[3, 5, [1, 3]]])
  assert.equal(s0.slice.dim, 3)
  const ab = await slice(await viewAt('#diagram_view ab'), [])
  const ba = await slice(await viewAt('#diagram_view ba'), [])
  assert.equal(geom(await slice(hb, [0])), geom(ab), 'the bottom slice of the half braid is a ; b')
  assert.equal(geom(await slice(hb, [4])), geom(ba), 'the top slice of the half braid is b ; a')
  const mid = await slice(hb, [2])
  assert.deepEqual(mid.slice.points.filter(p => p.dim === 2).map(p => [p.coord, p.gen]), [[[1, 1], 1], [[1, 3], 2]],
    'R1 has both scalars at one height')
  for (const p of mid.slice.points) assert.deepEqual(p.occ, [2, ...p.coord])
  log('✓ half braid: R0 = a ; b, R2 = b ; a (as shown on their own), R1 = a | b side by side')
  const bm = checkBuffers(mid, 'R1 of the half braid')
  const va = mid.slice.points.findIndex(p => p.gen === 1), vb = mid.slice.points.findIndex(p => p.gen === 2)
  assert.ok(bm.pos[3 * va] < bm.pos[3 * vb], 'a is drawn left of b')
  for (const h of [0, 1, 3, 4]) checkBuffers(await slice(hb, [h]), `half braid ${h}`)
  log('✓ shared adapter: pick ids, RGBA ids, row order, heights and segments on the half-braid frames')
  const w = await viewAt('#diagram_view wCell')
  const w0 = await slice(w, [])
  assert.equal(w0.dim, 4); assert.ok(!w0.slice, 'no geometry for a 4-diagram')
  assert.deepEqual(w0.axes.map(a => [a.dim, a.heights, a.events, a.eventLabels]), [[4, 3, [1], ['w']]])
  for (const sc of [s0, w0, await slice(w, [0]), await slice(w, [0, 1])])
    for (const a of sc.axes) assert.deepEqual(a.eventsChecked, a.events.map(() => true), 'every event checks against its neighbouring frames')
  assert.equal(geom(await slice(w, [0])), geom(await slice(await viewAt('#diagram_view hk'), [])), 'bottom of w is h ; k')
  assert.equal(geom(await slice(w, [2])), geom(await slice(await viewAt('#diagram_view idab'), [])), 'top of w is id (a ; b)')
  const w1 = await slice(w, [1, 1], { maxDim: 2 })
  assert.deepEqual(w1.axes.map(a => a.locked), [1, 1, undefined])
  assert.ok(w1.slice.points.some(p => p.gen === 5), 'the singular frame meets w')
  for (const h of [0, 1, 2, 3, 4]) checkBuffers(await slice(w, [0, h]), `frame ${h} of h ; k`)
  checkBuffers(w1, 'S0 S0 of w')
  log('✓ 4-cell w: R0 = h ; k, R1 = id (a ; b), S0 meets w; nested path [S0, S0]; adapter on its frames')
  await expectReject(doc.call(w.pos, NS + 'rpcSlice', { protocol: 99, view: w.props.view, path: [] }), 'protocol 99', 'decode/version')
  await expectReject(doc.call(w.pos, NS + 'rpcSlice', { protocol: P, view: w.props.view, path: 'R0' }), 'a malformed path', 'decode/version')
  await expectReject(doc.call(w.pos, NS + 'rpcSlice', { protocol: P, view: w.props.view, path: [0, 0, 0, 0, 0] }), 'a path longer than the dimension')
  await expectReject(doc.call(w.pos, NS + 'rpcSlice', { protocol: P, view: w.props.view, path: [], maxDim: 4 }), 'maxDim 4')
  await expectReject(doc.call(w.pos, NS + 'rpcSlice', { protocol: P, view: 123456, path: [] }), 'an unknown view token', 'select/stale')
  const bad = await doc.call(w.pos, NS + 'rpcSlice', { protocol: P, view: w.props.view, path: [3] })
  assert.ok(bad.error && /out of range/.test(bad.error), 'an out-of-range height is reported')
  log('✓ refusals: protocol, path length, maxDim; out-of-range height reported')
}

/** The internal editor: picks in the viewer of `diagram? internal` drive checked `attach` /
 * `finish` steps through versioned edits; the result is the replay `Tests/Widget/ReplayInternalEdit.lean`. */
async function iedit(lean) {
  console.log('internal editor (diagram? internal, rpcInternalSuggest / rpcInternalEdit)')
  const doc = new Doc(lean, join(here, 'fixtures', 'InternalEdit.lean'))
  await doc.open()
  const panel = async needle => {
    const pos = positionOf(doc.text, needle)
    pos.character += 1
    const ws = await doc.call(pos, 'Lean.Widget.getWidgets', pos)
    const w = ws.widgets.find(w => w.id === NS + 'DiagramView')
    assert.ok(w && w.props.edit, `no editing DiagramView at ${needle}`)
    return { pos, props: w.props }
  }
  const moves = async (v, occ) => doc.call(v.pos, NS + 'rpcInternalSuggest', { protocol: P, view: v.props.view, occ })
  const take = async (needle, occ, line) => {
    const v = await panel(needle)
    const r = await moves(v, occ)
    const i = r.candidates.findIndex(c => c.line === line)
    assert.ok(i >= 0 && r.candidates[i].ok, `no checked move '${line}' at ${occ}: ${JSON.stringify(r.candidates.map(c => c.line))}`)
    const te = await doc.call(v.pos, NS + 'rpcInternalEdit', { protocol: P, docVersion: r.docVersion, view: v.props.view, occ, index: i })
    assert.equal(te.textDocument.version, doc.version, 'a versioned edit')
    await doc.setText(applyEdits(doc.text, te.edits))
    log(`✓ pick ${occ.join('.')} → ${line}  (${r.candidates.length} checked move(s))`)
    return { v, r, i }
  }
  // 2D: f f f ⇛ f.  The second wire of the target (R0, wire S1 = coordinate 3) is covered by
  // both embeddings of m's source f f; take the second, then the last m, then close.
  const r0 = await moves(await panel('diagram? internal using Mon\n    start fff'), [0, 3])
  assert.deepEqual(r0.candidates.filter(c => c.boundary === 'target').map(c => c.line), ['attach m at target #1', 'attach m at target #2'])
  // refusals: a stale version, an index out of range, a wrong occurrence length
  const v0 = await panel('diagram? internal using Mon\n    start fff')
  await expectReject(doc.call(v0.pos, NS + 'rpcInternalEdit', { protocol: P, docVersion: r0.docVersion + 7, view: v0.props.view, occ: [0, 3], index: 0 }), 'a stale document version')
  await expectReject(doc.call(v0.pos, NS + 'rpcInternalEdit', { protocol: P, docVersion: r0.docVersion, view: v0.props.view, occ: [0, 3], index: 99 }), 'move number 99')
  await expectReject(doc.call(v0.pos, NS + 'rpcInternalSuggest', { protocol: P, view: v0.props.view, occ: [0] }), 'an occurrence of the wrong dimension', 'select/out-of-range')
  {
    // a manual edit above the block: the view token is bound to the text it was elaborated from
    const orig = doc.text
    const typed = orig.replace('namespace Diagram.Tests.InternalEdit', '-- typing\nnamespace Diagram.Tests.InternalEdit')
    assert.notEqual(typed, orig)
    await doc.setText(typed)
    await expectReject(doc.call(v0.pos, NS + 'rpcInternalSuggest', { protocol: P, view: v0.props.view, occ: [0, 3] }),
      'moves of a view elaborated from an older text', 'select/stale')
    await expectReject(doc.call(v0.pos, NS + 'rpcInternalEdit', { protocol: P, docVersion: doc.version, view: v0.props.view, occ: [0, 3], index: 0 }),
      'an edit of a view elaborated from an older text', 'select/stale')
    await expectReject(doc.call(v0.pos, NS + 'rpcInternalEdit', { protocol: P, docVersion: doc.version, view: v0.props.view, occ: '0.3', index: 0 }),
      'a malformed internal edit', 'decode/version')
    assert.equal(doc.text, typed, 'nothing was edited')
    await doc.setText(orig)
    log('✓ the internal view is refused after a manual edit above its block; nothing was edited')
  }
  await take('diagram? internal using Mon\n    start fff', [0, 3], 'attach m at target #2')
  await take('diagram? internal using Mon\n    start fff', [2, 1], 'attach m at target')
  const last = await panel('diagram? internal using Mon\n    start fff')
  const fin = await moves(last, [4, 1])
  assert.deepEqual(fin.candidates.map(c => c.line), ['finish f1'], 'only the close remains at the top f')
  await take('diagram? internal using Mon\n    start fff', [4, 1], 'finish f1')
  // 3D: (m f) ; m ⇛ (f m) ; m by attaching assoc at the top, picked at the vertex of the first m
  const v3 = await panel('diagram? internal using Mon\n    start monL')
  assert.equal(v3.props.dim, 3)
  await take('diagram? internal using Mon\n    start monL', [0, 1, 1], 'attach assoc at target')
  await take('diagram? internal using Mon\n    start monL', [2, 1, 1], 'finish monR')
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/^\s*diagram\? /m.test(doc.text), 'both blocks are closed')
  await checkReplay(lean, doc, 'InternalEdit')
}

/** The internal editor's homotopy moves (K4, K5): picks offer the checked `contract` / `expand`
 * steps at the target and at the source, with a bias where the unbiased contraction is refused;
 * the result is the replay `Tests/Widget/ReplayInternalMoves.lean`. */
/** Pick helpers for an internal editor fixture: `moves` asks for the candidates at an occurrence
 * of the block starting with `needle`, `take` inserts the named one, `homotopy` keeps the
 * contract / expand candidates. */
function movesHarness(doc) {
  const panel = async needle => {
    const pos = positionOf(doc.text, needle)
    pos.character += 1
    const ws = await doc.call(pos, 'Lean.Widget.getWidgets', pos)
    const w = ws.widgets.find(w => w.id === NS + 'DiagramView')
    assert.ok(w && w.props.edit, `no editing DiagramView at ${needle}`)
    return { pos, props: w.props }
  }
  const moves = async (needle, occ) => {
    const v = await panel(needle)
    return { v, r: await doc.call(v.pos, NS + 'rpcInternalSuggest', { protocol: P, view: v.props.view, occ }) }
  }
  const homotopy = r => r.candidates.filter(c => c.kind === 'contract' || c.kind === 'expand')
  const take = async (needle, occ, line) => {
    const { v, r } = await moves(needle, occ)
    const i = r.candidates.findIndex(c => c.line === line)
    assert.ok(i >= 0 && r.candidates[i].ok, `no checked move '${line}' at ${occ}: ${JSON.stringify(r.candidates.map(c => c.line))}`)
    const te = await doc.call(v.pos, NS + 'rpcInternalEdit', { protocol: P, docVersion: r.docVersion, view: v.props.view, occ, index: i })
    assert.equal(te.textDocument.version, doc.version, 'a versioned edit')
    await doc.setText(applyEdits(doc.text, te.edits))
    log(`✓ pick ${occ.join('.')} → ${line}  (${r.candidates.length} checked move(s))`)
  }
  return { moves, take, homotopy }
}

async function imoves(lean) {
  console.log('internal editor moves (contract / expand at target and source, bias)')
  const doc = new Doc(lean, join(here, 'fixtures', 'InternalMoves.lean'))
  await doc.open()
  const { moves, take, homotopy } = movesHarness(doc)
  // the interchange: at the identity both ends are offered; take the target ones
  const B = 'diagram? internal using Beads\n    start beads'
  const { r: b0 } = await moves(B, [0, 1, 1])
  assert.deepEqual(homotopy(b0).map(c => [c.line, c.boundary]),
    [['contract at target s0 2', 'target'], ['contract at source s0 2', 'source']])
  await take(B, [0, 1, 1], 'contract at target s0 2')
  const { r: b1 } = await moves(B, [2, 1, 1])
  assert.deepEqual(homotopy(b1).map(c => c.line), ['expand at target s0 s0 forward', 'expand at target s0 s0 backward'])
  await take(B, [2, 1, 1], 'expand at target s0 s0 forward')
  await take(B, [4, 1, 1], "finish beads'")
  // the swap from the source: the unbiased contraction is refused and offered with each bias
  const S = 'diagram? internal using Sc\n    start phiPsi'
  const { r: s0 } = await moves(S, [0, 1, 1])
  assert.deepEqual(homotopy(s0).map(c => c.line), [
    'contract at target s0 2 bias higher', 'contract at target s0 2 bias lower',
    'contract at source s0 2 bias higher', 'contract at source s0 2 bias lower'])
  await take(S, [0, 1, 1], 'contract at source s0 2 bias higher')
  const { r: s1 } = await moves(S, [0, 1, 1])
  assert.deepEqual(homotopy(s1).map(c => c.line), ['expand at source s0 s0 forward', 'expand at source s0 s0 backward'])
  await take(S, [0, 1, 1], 'expand at source s0 s0 backward')
  await take(S, [4, 1, 1], 'finish phiPsi')
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/^\s*diagram\? /m.test(doc.text), 'both blocks are closed')
  await checkReplay(lean, doc, 'InternalMoves')
}

/** The editor's `smooth` offers (K4, K5): offered only where smoothing changes the result, next to
 * the plain move, at the top level and through a path; the result is the replay `Tests/Widget/ReplayInternalSmooth.lean`. */
async function ismooth(lean) {
  console.log('internal editor smoothing (contract … smooth, expand … smooth in …)')
  const doc = new Doc(lean, join(here, 'fixtures', 'InternalSmooth.lean'))
  await doc.open()
  const { moves, take, homotopy } = movesHarness(doc)
  // two weak units: the contraction and its smoothing (to the identity), at both ends
  const U = 'diagram? internal using Sm\n    start units'
  const { r: u0 } = await moves(U, [0, 1, 1])
  assert.deepEqual(homotopy(u0).map(c => [c.line, c.boundary]), [
    ['contract at target s0 2', 'target'], ['contract at target s0 2 smooth', 'target'],
    ['contract at source s0 2', 'source'], ['contract at source s0 2 smooth', 'source']])
  await take(U, [0, 1, 1], 'contract at target s0 2 smooth')
  await take(U, [2, 0, 1], 'finish idA')
  // two weak units inside the singular slice `s0`: the contraction through the path, and its
  // smoothing (to the identity)
  const I = 'diagram? internal using Sm\n    start unitsIn'
  const { r: i0 } = await moves(I, [0, 1, 0, 1])
  assert.deepEqual(homotopy(i0).filter(c => c.boundary === 'target').map(c => c.line), [
    'contract at target s0 2 in s0', 'contract at target s0 2 smooth in s0'])
  await take(I, [0, 1, 0, 1], 'contract at target s0 2 smooth in s0')
  await take(I, [2, 0, 0, 1], 'finish idIdA')
  // the backward split inside `twice`: smoothing removes the redundant propagated cospan; the
  // forward split has nothing to smooth and is offered once
  const T = 'diagram? internal using Beads\n    start twice'
  const { r: t0 } = await moves(T, [0, 1, 1, 1])
  assert.deepEqual(homotopy(t0).filter(c => c.boundary === 'target').map(c => c.line), [
    'expand at target s0 s0 forward in s0', 'expand at target s0 s0 backward in s0',
    'expand at target s0 s0 backward smooth in s0'])
  await take(T, [0, 1, 1, 1], 'expand at target s0 s0 backward smooth in s0')
  await take(T, [2, 1, 1, 1], 'finish idBeads')
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  assert.ok(!/^\s*diagram\? /m.test(doc.text), 'both blocks are closed')
  await checkReplay(lean, doc, 'InternalSmooth')
}

/** Rejected moves (PLAN §11.1 item 4): a rule that does not check comes back among the rejected
 * candidates with its `docs/Syntax.md` code and a message, the server refuses to plan its edit,
 * and the source is unchanged.  Fixture `widget/test/fixtures/Rejected.lean`. */
async function rejected(lean) {
  console.log('Rejected moves: explained, never inserted')
  const doc = new Doc(lean, join(here, 'fixtures', 'Rejected.lean'))
  await doc.open()
  assert.deepEqual(lean.errors(doc.uri), [], 'the fixture elaborates')
  const orig = doc.text
  const explain = async (needle, selection, tactic, code, message) => {
    const p = await doc.panelAt(needle)
    const s = await doc.scene(p)
    const g = s.goals[0]
    const r = await doc.call(p.pos, NS + 'rpcSuggest', {
      protocol: P, goalIndex: 0, snapshot: s.snapshot, selection,
    })
    const rj = r.rejected.find(x => x.tactic === tactic)
    assert.ok(rj, `no rejected ${tactic}; got ${JSON.stringify(r.rejected)}`)
    assert.equal(rj.code, code, JSON.stringify(rj))
    assert.equal(rj.message, message)
    assert.ok(!r.candidates.some(c => c.result.tactic === tactic), 'a rejected move is not a checked candidate')
    await expectReject(doc.call(p.pos, NS + 'rpcPrepareEdit', {
      protocol: P, docVersion: s.docVersion, goalIndex: 0,
      snapshot: s.snapshot, action: rj.action,
    }), `the rejected \`${tactic}\``)
    assert.equal(doc.text, orig, 'the source is unchanged')
    log(`✓ [${code}] ${tactic}: ${message}`)
    return r
  }
  // R6: the antipode on the wrong port; the right one is still offered first
  const r6 = await explain('diagram? [HopfObj', { side: 'lhs', layers: [1, 3, 4] },
    'diagram_rw lhs [HopfObj.antipode_left A] at {1, 3, 4}', 'type/port',
    '`HopfObj.antipode_left A` expects port 1 of `𝒮` at wire 1, found wire 2')
  assert.equal(r6.candidates[0].result.tactic, 'diagram_rw lhs [HopfObj.antipode_right A]')
  // R1: erasing a double braid needs a symmetry; reported once, not once per direction
  const r1 = await explain('diagram? [Symmetric', { side: 'lhs', layers: [1, 2] },
    'diagram_rw lhs [SymmetricCategory.symmetry X (𝟙_ C)] at 1 2', 'rule/unlicensed',
    '`SymmetricCategory.symmetry X (𝟙_ C)` requires `SymmetricCategory C`, which `BraidedCategory C` does not provide')
  assert.equal(r1.rejected.filter(x => x.code === 'rule/unlicensed').length, 1)
  // R4: the module law meets the inner action on the wrong strand
  await explain('diagram? [ModObj', { side: 'rhs', layers: [3, 4] },
    'action_rw rhs [ModObj.assoc_flip M] at 3 4', 'select/no-match',
    'layers 3..4 do not match the source of `ModObj.assoc_flip M`: layer 3, `A ⊴ₗ γ`, acts with `A` on the strand, where the source needs `B`')
  assert.deepEqual(lean.errors(doc.uri), [], 'the fixture still elaborates')
}

/** A registered law under the action is offered by the palette whatever the rest of the document
 * holds (`Diagram.Widget.withCheckOptions`): the R4 block built from a marker with no rules, its
 * `close` still failing while the steps are inserted.  Fixture `widget/test/fixtures/RegistryR4.lean`. */
async function registryR4(lean) {
  console.log('R4 from the registry alone, in a block that does not close yet')
  const doc = new Doc(lean, join(here, 'fixtures', 'RegistryR4.lean'))
  await doc.open()
  await doc.step({ side: 'rhs', layers: [3] }, 'rhs exchange f past (A ⊴ₗ γ)', true)
  await doc.step(['rhs', 4, 5], 'rhs apply ModuleObject.assoc_flip', true)
  await doc.step(['lhs', 1, 2], 'lhs collect scalars', true)
  await doc.step({ side: 'lhs', layers: [1, 2], scalar: 1 }, 'lhs apply MonHom.mul_hom under action', true)
  await doc.step({ side: 'lhs', layers: [1], scalar: 1 }, 'lhs exchange under action', true)
  await doc.setText(doc.text.replace(/\n *diagram\?[^\n]*/, ''))
  assert.deepEqual(lean.errors(doc.uri), [], 'the block closes')
}

/** Editor integrity (PLAN §11.2, §11.3): every view carries a server-owned token bound to the
 * document, its version and the goals; a manual edit mid-script, a stale cursor, malformed
 * payloads and an RPC reconnect are refused or survived with coded messages, and nothing is
 * edited.  Works on a copy of `fixtures/R3.lean` in test/out/. */
async function integrity(lean) {
  console.log('Editor integrity: snapshot tokens, stale views, malformed payloads')
  mkdirSync(join(here, 'out'), { recursive: true })
  const file = join(here, 'out', 'IntegrityR3.lean')
  writeFileSync(file, readFileSync(join(here, 'fixtures', 'R3.lean'), 'utf8'))
  const doc = new Doc(lean, file)
  await doc.open()
  const suggest = (pos, scene, selection, goalIndex = 0) =>
    doc.call(pos, NS + 'rpcSuggest', { protocol: P, snapshot: scene.snapshot, goalIndex, selection })
  // each view gets its own opaque token; both stay valid while the document does not change
  const p0 = await doc.panelAt('diagram?')
  const s0 = await doc.scene(p0), s0b = await doc.scene(p0)
  assert.notEqual(s0.snapshot, s0b.snapshot, 'every view has its own token')
  assert.ok(!JSON.stringify(s0.snapshot).includes(doc.uri), 'the token is opaque')
  for (const s of [s0, s0b]) assert.ok((await suggest(p0.pos, s, { side: 'lhs', layers: [3] })).candidates.length > 0)
  log('✓ two views, two tokens, both valid')
  // the token survives a new RPC session (a reloaded InfoView): it is owned by the server
  {
    const sess = await lean.rpcConnect(doc.uri)
    const r = await lean.rpcCall(doc.uri, sess, p0.pos, NS + 'rpcSuggest',
      { protocol: P, snapshot: s0.snapshot, goalIndex: 0, selection: { side: 'lhs', layers: [3] } })
    assert.ok(r.candidates.some(c => c.result.tactic === 'diagram_exchange lhs at 3'))
    log('✓ the token is valid in a new RPC session')
  }
  await doc.step(['lhs', 3, 3], 'diagram_exchange lhs at 3')
  await doc.step(['lhs', 1, 3], 'diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3')
  // a manual edit mid-script, while the panel shows the view of the previous version: the user
  // deletes the last inserted step by hand
  const p1 = await doc.panelAt('diagram?')
  const s1 = await doc.scene(p1)
  const manual = doc.text.replace(/\n *diagram_rw lhs \[← IsComonHom\.hom_comul f\] at 1 3/, '')
  assert.notEqual(manual, doc.text)
  await doc.setText(manual)
  const sel = { side: 'lhs', layers: [2, 4] }
  await expectReject(suggest(p1.pos, s1, sel), 'moves for a view of the previous version', 'edit/stale-version')
  const action = { kind: 'rewrite', side: 'lhs', i: 2, j: 4, rule: 1, symm: false }
  await expectReject(doc.call(p1.pos, NS + 'rpcPrepareEdit',
    { protocol: P, snapshot: s1.snapshot, docVersion: doc.version, goalIndex: 0, action }),
    'an edit from a view of the previous version', 'edit/stale-version')
  // the InfoView may still hold the goals of the previous elaboration: a view of them is refused
  const pm = { ...p1, marker: (await doc.panelAt('diagram?')).marker }
  await expectReject(doc.call(p1.pos, NS + 'rpcScene', { protocol: P, goals: pm.goals, marker: pm.marker }),
    'a view of goals elaborated before the manual edit', 'select/stale')
  assert.equal(doc.text, manual, 'nothing was edited')
  // with the new goals the panel gets a new view, which checks moves against the edited script
  const p2 = await doc.panelAt('diagram?')
  const s2 = await doc.scene(p2)
  assert.notEqual(s2.goals[0].fingerprint, s1.goals[0].fingerprint)
  const r2 = await suggest(p2.pos, s2, { side: 'lhs', layers: [1, 2, 3] })
  assert.ok(r2.candidates.some(c => c.result.tactic === 'diagram_rw lhs [← IsComonHom.hom_comul f] at 1 3'),
    JSON.stringify(r2.candidates.map(c => c.result.tactic)))
  log('✓ manual edit mid-script: the old view and the old goals are refused; the new view follows the edited script')
  // text after the marker does not change its goals: the old goals still give a view, but every
  // token of the previous version is refused
  const tail = doc.text + '\n-- a comment after the proof\n'
  await doc.setText(tail)
  const s3 = await doc.scene(p2)
  assert.equal(s3.docVersion, doc.version)
  assert.notEqual(s3.snapshot, s2.snapshot)
  const sel3 = { side: 'lhs', layers: [3] }
  await expectReject(suggest(p2.pos, s2, sel3), 'the token of the version before the comment', 'edit/stale-version')
  assert.ok((await suggest(p2.pos, s3, sel3)).candidates.length > 0)
  log('✓ an edit after the marker: the same goals give a new view; the old token is refused')
  // a stale cursor: a line inserted above the marker moves it; the old marker range is refused
  const shifted = doc.text.replace('namespace Diagram', '-- a line above\nnamespace Diagram')
  await doc.setText(shifted)
  const p4 = await doc.panelAt('diagram?')
  await expectReject(doc.call(p4.pos, NS + 'rpcScene', { protocol: P, goals: p4.goals, marker: p2.marker }),
    'the marker range of the previous version', 'edit/out-of-range')
  // goals of an earlier elaboration that agree with the current ones (same metavariables, same
  // statements) are accepted: the view runs in the server's current contexts
  const s4a = await doc.call(p4.pos, NS + 'rpcScene', { protocol: P, goals: p2.goals, marker: p4.marker })
  assert.equal(s4a.docVersion, doc.version)
  log('✓ stale cursor: the old marker range is refused')
  // malformed payloads: coded refusals, never a crash; the server keeps answering
  const s4 = await doc.scene(p4)
  const errs4 = JSON.stringify(lean.errors(doc.uri))
  const call = (m, params) => doc.call(p4.pos, NS + m, params)
  const malformed = [
    ['rpcSuggest', { protocol: P }, 'a request with no fields', 'decode/version'],
    ['rpcSuggest', 42, 'a number as the request', 'decode/version'],
    ['rpcSuggest', { protocol: P, snapshot: s4.snapshot, goalIndex: 0, selection: 'lhs' }, 'a string as the selection', 'decode/version'],
    ['rpcSuggest', { protocol: P, snapshot: s4.snapshot, goalIndex: -1, selection: sel }, 'a negative goal index', 'decode/version'],
    ['rpcSuggest', { protocol: P, snapshot: s4.snapshot, goalIndex: 5, selection: sel }, 'goal 5 of a one-goal view', 'select/out-of-range'],
    ['rpcSuggest', { protocol: P, snapshot: 17, goalIndex: 0, selection: sel }, 'a number as the token', 'decode/version'],
    ['rpcSuggest', { protocol: 2, snapshot: s4.snapshot, goalIndex: 0, goals: p4.goals, selection: sel }, 'a protocol 2 request', 'decode/version'],
    ['rpcPrepareEdit', { protocol: P, snapshot: s4.snapshot, docVersion: doc.version, goalIndex: 0, action: { kind: 'exchange' } }, 'an action with missing fields', 'decode/version'],
    ['rpcPrepareEdit', { protocol: P, snapshot: s4.snapshot, docVersion: doc.version, goalIndex: 0, action: { ...action, kind: 'eval' } }, 'an action outside the vocabulary', 'decode/version'],
    ['rpcPrepareEdit', { protocol: P, snapshot: s4.snapshot, docVersion: doc.version, goalIndex: 0, action: { ...action, i: 40, j: 99 } }, 'layers outside the side'],
    ['rpcScene', { protocol: P, goals: 'x', marker: p4.marker }, 'a string as the goals', 'decode/version'],
    ['rpcScene', { protocol: P, goals: [{ ...p4.goals[0], ctx: { p: '987654321' } }], marker: p4.marker }, 'a forged context reference', 'decode/version'],
    ['rpcScene', { protocol: P, goals: p4.goals, marker: { start: { line: 9999, character: 0 }, end: { line: 9999, character: 8 } } }, 'a marker outside the document', 'edit/out-of-range'],
    ['rpcPrepareUndo', { protocol: P, insertedRange: 'all', insertedText: '' }, 'a string as the range', 'decode/version'],
    ['rpcProofSteps', { protocol: P, position: { line: 9999, character: 0 } }, 'a position outside the document', 'select/out-of-range'],
    ['rpcReplaceBlock', { protocol: P, snapshot: s4.snapshot, section: 0, fromStep: 0 }, 'an editor token for the reader', 'select/stale'],
  ]
  for (const [m, params, what, code] of malformed) await expectReject(call(m, params), what, code)
  // out-of-range selections either offer nothing or are refused with a code
  for (const selection of [{ side: 'lhs', layers: [40, 41] }, { side: 'middle', layers: [1] }, { side: 'lhs', layers: [], boundary: 30, wire: 9 }]) {
    try {
      const r = await suggest(p4.pos, s4, selection)
      assert.equal(r.candidates.length, 0, `nothing for ${JSON.stringify(selection)}`)
    } catch (e) { assert.ok(/^diagram \[[a-z]+\/[a-z-]+\]/.test(e.message), `uncoded: ${e.message}`) }
  }
  assert.equal(doc.text, shifted, 'nothing was edited')
  assert.ok((await suggest(p4.pos, await doc.scene(p4), sel3)).candidates.length > 0, 'the server still answers')
  assert.equal(JSON.stringify(lean.errors(doc.uri)), errs4, 'the diagnostics are unchanged')
  log(`✓ ${malformed.length + 3} malformed payloads refused with codes; the server keeps answering`)
}

/** Several goals at one marker: one token for the view, goal indices checked against it, a refused
 * move on one goal leaves the document and the others untouched, and a move on the second goal is
 * inserted with `on_goal 2 =>`, so it runs on that goal.  Works on a copy of `fixtures/Multi.lean`. */
async function multi(lean) {
  console.log('Several goals (one view, per-goal moves)')
  const file = join(here, 'out', 'MultiGoal.lean')
  mkdirSync(join(here, 'out'), { recursive: true })
  writeFileSync(file, readFileSync(join(here, 'fixtures', 'Multi.lean'), 'utf8'))
  const doc = new Doc(lean, file)
  await doc.open()
  assert.deepEqual(lean.errors(doc.uri), [])
  const p = await doc.panelAt('diagram?')
  const s = await doc.scene(p)
  assert.equal(s.goals.length, 2)
  const suggest = (goalIndex, selection) =>
    doc.call(p.pos, NS + 'rpcSuggest', { protocol: P, snapshot: s.snapshot, goalIndex, selection })
  await expectReject(suggest(2, { side: 'lhs', layers: [1] }), 'goal 3 of a two-goal view', 'select/out-of-range')
  const orig = doc.text
  await expectReject(doc.call(p.pos, NS + 'rpcPrepareEdit', {
    protocol: P, snapshot: s.snapshot, docVersion: doc.version, goalIndex: 1,
    action: { kind: 'exchange', side: 'lhs', i: 1, j: 1, rule: 0, symm: false } }), 'an exchange of dependent layers on goal 2')
  assert.equal(doc.text, orig, 'the refusal edits nothing')
  // the refusal does not consume the token: both goals still have their moves
  const r0 = await suggest(0, { side: 'lhs', layers: [3] })
  assert.ok(r0.candidates.some(c => c.result.tactic === 'diagram_exchange lhs at 3'), JSON.stringify(r0.candidates.map(c => c.result.tactic)))
  const r1 = await suggest(1, { side: 'lhs', layers: [1, 2] })
  const c = r1.candidates.find(c => c.result.tactic === 'diagram_rw lhs [IsComonHom.hom_comul f]')
  assert.ok(c, JSON.stringify(r1.candidates.map(c => c.result.tactic)))
  const pe = await doc.call(p.pos, NS + 'rpcPrepareEdit',
    { protocol: P, snapshot: s.snapshot, docVersion: doc.version, goalIndex: 1, action: c.action })
  assert.equal(pe.tactic, 'on_goal 2 => diagram_rw lhs [IsComonHom.hom_comul f]')
  await doc.setText(applyEdits(doc.text, pe.edit.edits))
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  const after = await doc.scene(await doc.panelAt('diagram?'))
  assert.equal(after.goals.length, 1 + c.result.after.length, 'the step acted on the second goal only')
  assert.equal(after.goals[0].fingerprint, s.goals[0].fingerprint, 'the first goal is untouched')
  if (after.goals.length > 1) assert.notEqual(after.goals[1].fingerprint, s.goals[1].fingerprint, 'the second goal moved')
  await expectReject(suggest(0, { side: 'lhs', layers: [3] }), 'the token of the view before the edit', 'edit/stale-version')
  log(`✓ goal 2 edited by \`${pe.tactic}\`; goal 1 untouched; the old token is refused`)
}

/** Duplicate display names and long Unicode labels (`fixtures/Labels.lean`): two atoms displayed
 * `e` are two layers, each move names its occurrence and rewrites the selected one; a long label
 * with characters outside the BMP and a rule named with CJK characters and an emoji are carried
 * whole, and the inserted line, its range and its undo count UTF-16 units.  The result is the
 * replay `Tests/Widget/ReplayLabels.lean`. */
async function labels(lean) {
  console.log('Duplicate display names and long Unicode labels')
  const doc = new Doc(lean, join(here, 'fixtures', 'Labels.lean'))
  await doc.open()
  const lhs = async () => (await doc.scene(await doc.panelAt('diagram?'))).goals[0].sides[0].layers
  assert.deepEqual((await lhs()).map(l => l.label), ['e', 'g', 'e'], 'two layers labelled e')
  {
    const p = await doc.panelAt('diagram?'), s = await doc.scene(p)
    const at = async ls => (await doc.call(p.pos, NS + 'rpcSuggest', { protocol: P, snapshot: s.snapshot, goalIndex: 0,
      selection: { side: 'lhs', layers: ls } }))
    const r3 = await at([3])
    assert.deepEqual(r3.candidates.map(c => c.result.tactic), ['diagram_rw lhs [he] occ 2', 'diagram_rw lhs [he] at 3 3'])
    assert.deepEqual(r3.rejected.map(r => [r.tactic, r.code]), [['diagram_rw lhs [hA] at 3 3', 'select/no-match']])
    const r1 = await at([1])
    assert.deepEqual(r1.candidates.map(c => c.result.tactic),
      ['diagram_rw lhs [hA]', 'diagram_rw lhs [he] occ 1', 'diagram_rw lhs [hA] at 1 1', 'diagram_rw lhs [he] at 1 1'])
    log('✓ two atoms displayed `e`: the moves name the occurrence (occ 1, occ 2) or the layers; hA only on the first')
  }
  await doc.step(['lhs', 3, 3], 'diagram_rw lhs [he] occ 2')
  assert.deepEqual((await lhs()).map(l => l.term), ['e', 'g'], 'occ 2 rewrote the second e')
  await doc.step(['lhs', 1, 1], 'diagram_rw lhs [hA]')
  await doc.step(['lhs', 1, 1], 'diagram_close')
  const long = '𝓐𝓵𝓹𝓱𝓪_𝔟𝔢𝔱𝔞_ℂℍ_αβγδεζηθικμνξοπρστυφχψω_über'
  assert.deepEqual((await lhs()).map(l => l.label), [long, '«逆向きの射»'], 'the long label is whole')
  // insert, undo, insert again: the ranges are in UTF-16 units
  const before = doc.text
  const { pe } = await doc.step(['lhs', 1, 2], 'diagram_rw lhs [«長い名前🙂»]')
  const lines = doc.text.split('\n')
  const ins = pe.insertedRange
  assert.equal(lines[ins.start.line].slice(ins.start.character), 'diagram_rw lhs [«長い名前🙂»]')
  assert.equal(pe.newSelection.start.line, ins.start.line + 1, 'the cursor follows the marker')
  const p = await doc.panelAt('diagram?')
  const te = await doc.call(p.pos, NS + 'rpcPrepareUndo', { protocol: P, insertedRange: pe.insertedRange, insertedText: pe.insertedText })
  await doc.setText(applyEdits(doc.text, te.edits))
  assert.equal(doc.text, before, 'undo restores the text exactly')
  log('✓ a line with a CJK and emoji rule name: inserted, its range read back in UTF-16 units, undone exactly')
  await doc.step(['lhs', 1, 2], 'diagram_rw lhs [«長い名前🙂»]')
  await doc.step({ side: 'lhs', layers: [], boundary: 0, wire: 0 }, 'diagram_close')
  // the panel's label widths: columns, not UTF-16 units; shortened at a character boundary
  assert.equal(labelColumns(long), 42, 'one column per character, astral or not')
  assert.equal(labelColumns('«逆向きの射»'), 12, 'two columns per CJK character')
  assert.equal(labelColumns('🙂'), 2)
  assert.equal(labelColumns('e\u0301'), 1, 'a combining mark takes no column')
  const short = fitLabel(long)
  assert.ok(short.endsWith('…') && labelColumns(short) <= MAX_LABEL_COLUMNS && long.startsWith(short.slice(0, -1)), short)
  assert.equal(fitLabel('e\u0301'.repeat(30), 5), 'e\u0301'.repeat(4) + '…', 'a mark stays with its letter')
  assert.equal(fitLabel('«逆向きの射»'), '«逆向きの射»')
  log(`✓ label widths in columns; ${long} is drawn as ${short}`)
  assert.deepEqual(lean.errors(doc.uri), [], 'the edited document has no errors')
  await checkReplay(lean, doc, 'Labels')
}

/** Read-only documents: a copy of `fixtures/R3.lean` (and of `fixtures/InternalEdit.lean`)
 * without write permission.  The views say so before any request (`readOnly`), moves are still
 * checked, and every edit is refused with `edit/out-of-range`; once writable again the views offer
 * edits. */
async function readonly(lean) {
  console.log('Read-only documents')
  mkdirSync(join(here, 'out'), { recursive: true })
  const file = join(here, 'out', 'ReadOnlyR3.lean')
  writeFileSync(file, readFileSync(join(here, 'fixtures', 'R3.lean'), 'utf8'))
  chmodSync(file, 0o444)
  const ifile = join(here, 'out', 'ReadOnlyInternal.lean')
  writeFileSync(ifile, readFileSync(join(here, 'fixtures', 'InternalEdit.lean'), 'utf8'))
  chmodSync(ifile, 0o444)
  let writable = true
  try { accessSync(file, fsc.W_OK) } catch { writable = false }
  if (writable) {
    // the superuser can write any file: there is no read-only file to test with
    chmodSync(file, 0o644); chmodSync(ifile, 0o644)
    log('(skipped: this user can write a file without write permission)')
    return
  }
  try {
    const doc = new Doc(lean, file)
    await doc.open()
    const p = await doc.panelAt('diagram?')
    const s = await doc.scene(p)
    assert.match(s.readOnly ?? '', /`ReadOnlyR3\.lean` is read-only/, `the scene says the file is read-only: ${s.readOnly}`)
    const r = await doc.call(p.pos, NS + 'rpcSuggest', { protocol: P, snapshot: s.snapshot, goalIndex: 0, selection: { side: 'lhs', layers: [3] } })
    const c = r.candidates.find(c => c.result.tactic === 'diagram_exchange lhs at 3')
    assert.ok(c, 'moves are still checked')
    const e = await expectReject(doc.call(p.pos, NS + 'rpcPrepareEdit',
      { protocol: P, snapshot: s.snapshot, docVersion: doc.version, goalIndex: 0, action: c.action }), 'an edit of a read-only file', 'edit/out-of-range')
    assert.match(e.message, /read-only: edits are unavailable; nothing was edited/)
    await expectReject(doc.call(p.pos, NS + 'rpcPrepareUndo',
      { protocol: P, insertedRange: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } }, insertedText: 'i' }),
      'an undo in a read-only file', 'edit/out-of-range')
    const pv = await doc.call(p.pos, NS + 'rpcProofSteps', { protocol: P, position: p.pos })
    assert.match(pv.readOnly ?? '', /read-only/, 'the reader says so too')
    assert.equal(readFileSync(file, 'utf8'), doc.text, 'the file is unchanged')
    // the check is made for each view: writable again, the next view offers edits
    chmodSync(file, 0o644)
    const s2 = await doc.scene(p)
    assert.equal(s2.readOnly, undefined, 'a writable file has no readOnly')
    const pe = await doc.call(p.pos, NS + 'rpcPrepareEdit',
      { protocol: P, snapshot: s2.snapshot, docVersion: doc.version, goalIndex: 0, action: c.action })
    assert.equal(pe.tactic, 'diagram_exchange lhs at 3')
    log(`✓ read-only file: the scene and the reader say "${s.readOnly}"; moves checked, edits refused; writable again, edits planned`)
    // the internal editor
    const idoc = new Doc(lean, ifile)
    await idoc.open()
    const ipos = positionOf(idoc.text, 'diagram? internal using Mon\n    start fff'); ipos.character += 1
    const ws = await idoc.call(ipos, 'Lean.Widget.getWidgets', ipos)
    const w = ws.widgets.find(w => w.id === NS + 'DiagramView')
    const im = await idoc.call(ipos, NS + 'rpcInternalSuggest', { protocol: P, view: w.props.view, occ: [0, 3] })
    assert.match(im.readOnly ?? '', /read-only/)
    assert.ok(im.candidates.some(c => c.ok), 'internal moves are still checked')
    await expectReject(idoc.call(ipos, NS + 'rpcInternalEdit', { protocol: P, docVersion: im.docVersion, view: w.props.view, occ: [0, 3], index: 0 }),
      'an internal edit of a read-only file', 'edit/out-of-range')
    log('✓ read-only file, internal editor: moves shown with readOnly, the edit refused')
  } finally {
    chmodSync(file, 0o644); chmodSync(ifile, 0o644)
  }
}

/** Requests overtaken by an edit of the document: the server drops their answers
 * (`limit/cancelled`) instead of answering for the previous version.  A check takes a few
 * milliseconds, so the document sets `diagram.test.holdUntilEdit`: the server holds each check
 * until the edit has reached it, and the outcome does not depend on timing. */
async function cancel(lean) {
  console.log('Requests cancelled by an edit')
  mkdirSync(join(here, 'out'), { recursive: true })
  const file = join(here, 'out', 'CancelR3.lean')
  const src = readFileSync(join(here, 'fixtures', 'R3.lean'), 'utf8')
  const ns = 'namespace Diagram.Tests.Widget.ReplayR3\n'
  assert.ok(src.includes(ns))
  writeFileSync(file, src.replace(ns, ns + '\nset_option diagram.test.holdUntilEdit true\n'))
  const doc = new Doc(lean, file)
  await doc.open()
  /** Send `didChange` without waiting for the new elaboration. */
  const edit = t => {
    doc.text = t; doc.version++
    lean.notify('textDocument/didChange', { textDocument: { uri: doc.uri, version: doc.version }, contentChanges: [{ text: t }] })
  }
  for (const [method, what] of [['rpcPrepareEdit', 'an edit'], ['rpcSuggest', 'a check of moves']]) {
    const p = await doc.panelAt('diagram?')
    const s = await doc.scene(p)
    const sel = { side: 'lhs', layers: [3] }
    const action = { kind: 'exchange', side: 'lhs', i: 3, j: 3, rule: 0, symm: false }
    const v = doc.version
    const req = doc.call(p.pos, NS + method, method === 'rpcSuggest'
      ? { protocol: P, snapshot: s.snapshot, goalIndex: 0, selection: { ...sel, layers: [1, 2, 3] } }
      : { protocol: P, snapshot: s.snapshot, docVersion: v, goalIndex: 0, action })
    edit(doc.text + `\n-- typed while ${what} ran\n`)
    await expectReject(req, `${what} overtaken by an edit`, 'limit/cancelled')
    await lean.request('textDocument/waitForDiagnostics', { uri: doc.uri, version: doc.version })
  }
  assert.ok(!doc.text.includes('diagram_exchange lhs at 3'), 'nothing was edited')
  log('✓ requests overtaken by an edit are refused with a code; nothing was edited')
}

const lean = new LeanServer(pkg, { log: process.env.LSP_LOG === '1' })
try {
  await lean.initialize(pathToFileURL(pkg).href)
  // `ONLY=replace,reader node test/protocol.mjs` runs a subset
  const only = process.env.ONLY?.split(',')
  const parts = { r3, r4, r1, r3p, blockR3, blockR4, blockR1, demos, reader, replace, view, iedit, imoves, ismooth,
    rejected, registryR4, integrity, multi, labels, readonly, cancel }
  for (const [name, f] of Object.entries(parts)) if (!only || only.includes(name)) await f(lean)
  console.log('protocol harness: all checks passed')
} catch (e) {
  console.error('FAILED:', e)
  process.exitCode = 1
} finally {
  await lean.shutdown()
}
