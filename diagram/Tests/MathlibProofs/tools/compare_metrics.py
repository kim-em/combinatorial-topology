#!/usr/bin/env python3
"""Published proof comparison (PLAN §10.2 M2, §11.1 item 6): docs/ProofComparison.md.

Usage (from diagram/):
  python3 -I Tests/MathlibProofs/tools/compare_metrics.py            # regenerate the document
  python3 -I Tests/MathlibProofs/tools/compare_metrics.py --check    # fail if it is stale (CI);
      # also checks the `file#Ln` line links of the reader walkthroughs in docs/reader-trial/
  python3 -I Tests/MathlibProofs/tools/compare_metrics.py --measure [RUNS [FILE...]]
      # re-measure elaboration times and baseline citations into tools/comparison_inputs.json
      # (needs a built package: run with LAKE_RESTORE_ARTIFACTS=true after `lake build` of the
      # files below), then regenerate the document; with FILEs (e.g. Tests/Demos/R7) only
      # those are re-timed

`--check` and plain generation read only files in the repository: the baseline metrics are those
of `manifest.json` (R0, `baseline_metrics.py`), the re-proof and demo metrics are recomputed from
the Lean sources with the same counting (`baseline_metrics.metrics`), and measured quantities
(times, baseline lemma citations) come from `tools/comparison_inputs.json`.

Counting, per proof body (statement, attributes and docstring excluded; a re-proof body runs from
the `:=` that ends its statement to the next command at column 0):
* code lines and tokens: `baseline_metrics.metrics` (nonblank, not comment-only; trailing `--`
  comments dropped before tokenizing);
* positional: `slice_lhs`/`slice_rhs`, plus every numeric layer position (`at i j`, `at i..j`,
  `select i`) of a diagram or action step; tie-breaks (`occ n`, `#k`, `including t`) are counted
  separately;
* law moves: steps that cite a law or hypothesis (each rule of a `diagram_rw`/`action_rw`/
  `action_scalar_rw` list, `diagram_insert`, `diagram_slide`, `diagram_contract_antipode`,
  `diagram_exact`, a block `apply`, `fold`, `slide`, `insert` or `insert_unit`, an ordinary `rw`
  rule or `exact`, a term proof);
* structural steps: `diagram_exchange`/`action_exchange`/`action_scalar_exchange`/block
  `exchange`, `diagram_expand`, `action_collect`/block `collect`, `diagram_convolution`/block
  `convolution inverses`, block `reassociate`, `whisker`, `focus`, `slice`, block `via` (it cites
  no law: `decide braided` checks it), and the closes;
* baseline citations: the lemma names in the baseline's `rw`/`simp`/`simp_rw`/`simp only` lists
  and `exact`/`apply` heads (most are structural bookkeeping: associativity, whiskering);
* time: `elaborating proof of <decl>` of `lake env lean -Dtrace.profiler=true`, minimum over the
  runs, baseline and re-proof measured in the same session.
"""
import json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.normpath(os.path.join(HERE, '..', '..', '..'))       # diagram/
ROOT = os.path.dirname(PKG)
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import baseline_metrics as bm                                       # noqa: E402

OUT = os.path.join(ROOT, 'docs', 'ProofComparison.md')
INPUTS = os.path.join(HERE, 'comparison_inputs.json')
MANIFEST = os.path.join(HERE, '..', 'manifest.json')

RP, DM = 'Tests/Reproofs/', 'Tests/Demos/'
# Per baseline region (manifest `baseline.declaration` without `DiagramTests.MathlibProofs.`):
# the re-proof (file, declaration) and its target-specific helpers.
REPROOFS = {
    'R1.braiding_leftUnitor_aux₂': [(RP + 'R1BraidingLeftUnitor', 'braiding_leftUnitor_aux₂')],
    'R1.braiding_leftUnitor': [(RP + 'R1BraidingLeftUnitor', 'braiding_leftUnitor')],
    'R2.one_comul': [(RP + 'R2BimonCompatibility', 'one_comul')],
    'R2.mul_counit': [(RP + 'R2BimonCompatibility', 'mul_counit')],
    'R2.compatibility': [(RP + 'R2BimonCompatibility', 'compatibility')],
    'R3.hom_antipode': [(RP + 'R3HomAntipode', 'hom_antipode')],
    'R4.one_smul': [(RP + 'R4ScalarRestriction', 'one_smul')],
    # (`scalarRestriction` itself, `smul := …` and the two fields, is not counted on either side:
    # Mathlib's `where` lines are outside its regions.)
    'R4.mul_smul': [(RP + 'R4ScalarRestriction', 'mul_smul')],
    'R4.scalarRestriction_hom': [(RP + 'R4ScalarRestriction', 'scalarRestriction_hom')],
    'R5.tensor_associativity': [(RP + 'R5TensorAssociativity', 'tensor_associativity')],
    'R5.Mon_tensor_mul_assoc': [(RP + 'R5TensorAssociativity', 'Mon_tensor_mul_assoc')],
    'R5.tensorHom_one_hom': [(RP + 'R5TensorAssociativity', 'tensorHom_one_hom')],
    'R5.tensorHom_mul_hom': [(RP + 'R5TensorAssociativity', 'tensorHom_mul_hom_explicit'),
                             (RP + 'R5TensorAssociativity', 'tensorHom_mul_hom'),
                             (RP + 'R5TensorAssociativity', 'isMonHom_tensorHom')],
    'R6.mul_antipode₁': [(RP + 'R6MulAntipode', 'mul_antipode₁')],
    'R6.mul_antipode₂': [(RP + 'R6MulAntipode', 'mul_antipode₂')],
    'R6.mul_antipode': [(RP + 'R6MulAntipode', 'mul_antipode')],
    'R7.antipode_comul₁': [(RP + 'R7AntipodeComul', 'antipode_comul₁')],
    'R7.antipode_comul₂': [(RP + 'R7AntipodeComul', 'antipode_comul₂')],
    'R7.antipode_comul': [(RP + 'R7AntipodeComul', 'antipode_comul')],
    'R8.antipode_antipode': [(RP + 'R8AntipodeAntipode', 'antipode_antipode')],
}
# Derived tests (no Mathlib declaration): baseline = the local R0 file.
DERIVED = {
    'DerivedBraidedModule': (
        [('Tests/MathlibProofs/DerivedBraidedModule', 'mul_smul'),
         ('Tests/MathlibProofs/DerivedBraidedModule', 'one_smul')],
        [(RP + 'DerivedBraidedModule', 'tensorHom_mul_hom'),
         (RP + 'DerivedBraidedModule', 'tensorHom_one_hom'),
         (RP + 'DerivedBraidedModule', 'isMonHom_tensorHom'),
         (RP + 'DerivedBraidedModule', 'mul_smul'),
         (RP + 'DerivedBraidedModule', 'one_smul'),
         (RP + 'DerivedBraidedModule', 'braidedModule')]),
    'DerivedAntipodeUnique': (
        [('Tests/MathlibProofs/DerivedAntipodeUnique', 'antipode_unique_conv'),
         ('Tests/MathlibProofs/DerivedAntipodeUnique', 'antipode_unique')],
        [(RP + 'DerivedAntipodeUnique', 'antipode_unique'),
         (RP + 'DerivedAntipodeUnique', 'antipode_unique_conv')]),
}
# Readable scripts (`diagram conventional` blocks, Tests/Demos/).
DEMOS = {
    'R2.one_comul': [(DM + 'R2', 'one_comul')],
    'R2.mul_counit': [(DM + 'R2', 'mul_counit')],
    'R2.compatibility': [(DM + 'R2', 'compatibility')],
    'R3.hom_antipode': [(DM + 'R3', 'hom_antipode')],
    'R4.one_smul': [(DM + 'R4', 'one_smul')],
    'R4.mul_smul': [(DM + 'R4', 'mul_smul')],
    'R4.scalarRestriction_hom': [(DM + 'R4', 'scalarRestriction_hom')],
    'R6.mul_antipode₁': [(DM + 'R6', 'mul_antipode₁')],
    'R6.mul_antipode₂': [(DM + 'R6', 'mul_antipode₂')],
    'R6.mul_antipode': [(DM + 'R6', 'mul_antipode')],
    'R7.antipode_comul₁': [(DM + 'R7', 'antipode_comul₁')],
    'R7.antipode_comul₂': [(DM + 'R7', 'antipode_comul₂')],
    'R7.antipode_comul': [(DM + 'R7', 'antipode_comul')],
    'R1.braiding_leftUnitor_aux₂': [(DM + 'R1', 'braiding_leftUnitor_aux₂')],
    'R1.braiding_leftUnitor': [(DM + 'R1', 'braiding_leftUnitor')],
    'R5.tensor_associativity': [(DM + 'R5', 'tensor_associativity')],
    'R5.Mon_tensor_mul_assoc': [(DM + 'R5', 'Mon_tensor_mul_assoc')],
    'R5.tensorHom_one_hom': [(DM + 'R5', 'tensorHom_one_hom_explicit'),
                             (DM + 'R5', 'tensorHom_one_hom')],
    'R5.tensorHom_mul_hom': [(DM + 'R5', 'tensorHom_mul_hom_explicit'),
                             (DM + 'R5', 'tensorHom_mul_hom'),
                             (DM + 'R5', 'isMonHom_tensorHom')],
    'R8.antipode_antipode': [(DM + 'R8', 'antipode_antipode')],
    # derived tests (keys of DERIVED): the baseline is the local R0 file
    'DerivedBraidedModule': [(DM + 'BraidedModule', 'tensor_one_def'),
                             (DM + 'BraidedModule', 'tensor_mul_def'),
                             (DM + 'BraidedModule', 'mul_smul'),
                             (DM + 'BraidedModule', 'one_smul'),
                             (DM + 'BraidedModule', 'braidedModule')],
    'DerivedAntipodeUnique': [(DM + 'AntipodeUnique', 'antipode_unique'),
                              (DM + 'AntipodeUnique', 'antipode_unique_conv')],
}
# The two long helpers of §11.1 item 6.
LONG = ['R6.mul_antipode₂', 'R7.antipode_comul₂']
# Shared template cost: declarations used by several targets (counted whole, statement included).
SHARED = [
    # (file, text that starts the declaration, label, used by)
    ('Diagram/Conventional/Convolution', 'theorem conv_mul_eq_one_iff', 'conv_mul_eq_one_iff',
     'R3, R6, R7, R8, uniqueness'),
    ('Diagram/Conventional/Convolution', 'theorem conv_eq_of_inverses', 'conv_eq_of_inverses',
     'R3, R6, R7, R8'),
    ('Diagram/Tactic/Convolution', 'macro "diagram_convolution"', 'diagram_convolution (macro)',
     'R3, R6, R7, R8'),
    ('Diagram/Conventional/Braided', 'theorem tensorμ_unfold', 'tensorμ_unfold',
     'R2, R5, R6, R7'),
    ('Diagram/Tactic/Select', 'syntax (name := diagramContractAntipode)',
     'diagram_contract_antipode (syntax)', 'R3, R6, R7, R8'),
    ('Diagram/Tactic/Select', 'elab_rules : tactic\n  | `(tactic| diagram_contract_antipode',
     'diagram_contract_antipode (elaborator)', 'R3, R6, R7, R8'),
    ('Diagram/Tactic/Template/Mathlib', 'diagram_template HopfMonoid', 'HopfMonoid (template)',
     'R3 script'),
    ('Diagram/Tactic/Template/Mathlib', 'diagram_template ModuleObject', 'ModuleObject (template)',
     'R4 script'),
    ('Diagram/Tactic/Template/Mathlib', 'diagram_template MonoidObject', 'MonoidObject (template)',
     'R4, R6 scripts'),
]

# §11.1 item 6 reader checklist: (question, item, file, text that occurs once in the file, theorem).
# The line number is looked up, so the table follows the scripts.  Readable scripts are preferred;
# a target without one points at its re-proof.
CHECKLIST = [
    ('Crossing direction', 'R2: the middle crossing of the four-strand shuffle is the positive '
     '`(β_ M M).hom`, folded into `tensorμ M M M M`', DM + 'R2',
     'lhs apply ← tensorμ_unfold at ((β_ M M).hom)', 'Diagram.Conventional.tensorμ_unfold'),
    ('Crossing direction', 'R1: the inserted pair is `β_X𝟙 ≫ β_X𝟙⁻¹`; the hexagon, read '
     'backwards, folds the two positive crossings into `β_X(𝟙⊗𝟙)`', DM + 'R1',
     'lhs apply ← braiding_tensor_right_hom              --', 'BraidedCategory.braiding_tensor_right_hom'),
    ('Crossing direction', 'R5 morphism law: `f` and then `g` slide up through the positive '
     'crossing `β_ W Y` by braiding naturality', DM + 'R5',
     'rhs apply braiding_naturality_right                -- f', 'BraidedCategory.braiding_naturality_right'),
    ('Crossing direction', 'braided module: `h ⊗ h` moves through the crossing `β_ B A` of the '
     'multiplication of `A ⊗ B` by the R5 law', DM + 'BraidedModule',
     'rhs apply ← (R5.tensorHom_mul_hom_explicit f g) under action  --',
     'Diagram.Demos.R5.tensorHom_mul_hom_explicit'),
    ('Crossing direction', 'R7: the two crossings come right-then-left, so the *reverse* hexagon, '
     'read backwards, fuses them into one crossing of `q₂` with `p₂ ⊗ q₁`', DM + 'R7', 'hexagon_reverse A A A)        -- q₂',
     'BraidedCategory.hexagon_reverse'),
    ('Crossing direction', 'R7: the forward hexagon is refused at the same point',
     DM + 'R7', 'lhs apply ← (BraidedCategory.hexagon_forward A A A)',
     'BraidedCategory.hexagon_forward'),
    ('Crossing direction', 'R7: the result exposes the order `Δ ≫ β ≫ (𝒮 ⊗ 𝒮)`', DM + 'R7',
     '𝒮[A] ≫ Δ[A] = Δ[A] ≫ (β_ _ _).hom ≫ (𝒮[A] ⊗ₘ 𝒮[A])', 'HopfObj.antipode_comul'),
    ('Crossing direction', 'R6: the *forward* hexagon, read backwards, fuses the two crossings into '
     'one crossing of `x₂` with `y₁ ⊗ y₂`', DM + 'R6',
     'lhs apply ← (BraidedCategory.hexagon_forward A A A)    -- x₂', 'BraidedCategory.hexagon_forward'),
    ('Crossing direction', 'R6: the result exposes the order `(𝒮 ⊗ 𝒮) ≫ β ≫ μ`',
     DM + 'R6', 'μ[A] ≫ 𝒮[A] = (𝒮[A] ⊗ₘ 𝒮[A]) ≫ (β_ _ _).hom ≫ μ[A]',
     'HopfObj.mul_antipode'),
    ('Antipode application', 'R3 left branch: `Δ ≫ 𝒮 ▷ B ≫ μ` after `f` slid through `Δ`',
     DM + 'R3', 'lhs apply (HopfObj.antipode_left B)', 'HopfObj.antipode_left'),
    ('Antipode application', 'R3 right branch: `Δ ≫ A ◁ 𝒮 ≫ μ` after `f` slid through `μ`',
     DM + 'R3', 'lhs apply (HopfObj.antipode_right A)', 'HopfObj.antipode_right'),
    ('Antipode application', 'R7 `antipode_comul₁`: `S p · q` after the bimonoid fold',
     DM + 'R7', 'lhs apply (HopfObj.antipode_left A)           --', 'HopfObj.antipode_left'),
    ('Antipode application', 'R7 `antipode_comul₂`: `p₂ S q₁` (antipode on the right port)',
     DM + 'R7', 'lhs apply (HopfObj.antipode_right A)                       -- p₂',
     'HopfObj.antipode_right'),
    ('Antipode application', 'R7 `antipode_comul₂`: `p₁ S q₂`', DM + 'R7',
     'lhs apply (HopfObj.antipode_right A)                       -- p₁', 'HopfObj.antipode_right'),
    ('Antipode application', 'R7: `antipode_left` on `p₂ S q₁` is refused', DM + 'R7',
     '      lhs apply (HopfObj.antipode_left A)\n', 'HopfObj.antipode_left'),
    ('Antipode application', 'R6 `mul_antipode₁`: `S(x y) · (x y)` after the bimonoid fold',
     DM + 'R6', 'lhs apply (HopfObj.antipode_left A)           --',
     'HopfObj.antipode_left'),
    ('Antipode application', 'R6 `mul_antipode₂`: `y₁ S y₂`', DM + 'R6',
     'lhs apply (HopfObj.antipode_right A)                   -- y₁', 'HopfObj.antipode_right'),
    ('Antipode application', 'R6 `mul_antipode₂`: `x₁ S x₂`', DM + 'R6',
     'lhs apply (HopfObj.antipode_right A)                   -- x₁', 'HopfObj.antipode_right'),
    ('Antipode application', 'R6: `antipode_left` on `y₁ S y₂` is refused', DM + 'R6',
     '      lhs apply (HopfObj.antipode_left A)\n', 'HopfObj.antipode_left'),
    ('Antipode application', 'R8: `Δ ≫ 𝒮 ▷ A ≫ μ` after the commutativity move and the R6 fold',
     DM + 'R8', 'lhs apply (HopfObj.antipode_left A)         -- Δ', 'HopfObj.antipode_left'),
    ('Antipode application', 'R8: the commutativity move `μ = β ≫ μ` (hypothesis `comm`), without '
     'which the R6 fold has no occurrence', DM + 'R8', 'lhs apply ← comm', 'comm'),
    ('Role of f (R4)', 'the restricted action is `f ⊵ₗ M ≫ γ[B,M]`: `f` changes scalars before '
     'the `B`-action', DM + 'R4', 'smul := f ⊵ₗ M ≫ γ[B,M]',
     'Mod.scalarRestriction'),
    ('Role of f (R4)', '`mul_smul`, right side: the outer `f` is exchanged past the inner action',
     DM + 'R4', 'rhs exchange f past (A ⊴ₗ γ[B,M])', 'MonoidalLeftAction.action_exchange'),
    ('Role of f (R4)', '`mul_smul`, left side: the two copies of `f` are combined, under the '
     'action, by multiplicativity', DM + 'R4',
     'lhs apply (IsMonHom.mul_hom f) under action', 'IsMonHom.mul_hom'),
    ('Role of f (R4)', '`one_smul`: `f` preserves the unit', DM + 'R4',
     'lhs apply (IsMonHom.one_hom f) under action', 'IsMonHom.one_hom'),
    ('Role of f (R4)', '`scalarRestriction_hom`: `f` is exchanged past `B ⊴ₗ g`, then `g` is a '
     '`B`-module map', DM + 'R4',
     'rhs apply ← (IsModHom.smul_hom (A := B) (f := g))',
     'IsModHom.smul_hom'),
    ('Role of f (R4)', 'braided module: `h = f ⊗ₘ g` plays the role of `f`, exchanged past the '
     'inner action', DM + 'BraidedModule', '-- h past the inner action',
     'MonoidalLeftAction.action_exchange'),
]

def locate(rel, text):
    src = '\n'.join(read(rel))
    k = src.find(text)
    if k < 0 or src.find(text, k + 1) >= 0:
        raise SystemExit(f'compare_metrics: checklist text occurs {src.count(text)} times in '
                         f'{rel}: {text!r}')
    return src[:k + len(text) - len(text.lstrip())].count('\n') + 1

# Why some re-proofs of §1.2 are longer or slower than their baselines (checked against the table
# by hand when it changes).
REGRESSION_NOTE = (
    'R2 is even: each baseline is a one-word `simp` over the `@[simp]` bimonoid lemmas, and each '
    're-proof is one `diagram_exact` that names the laws used (`compatibility`: the '
    'compatibility law read backwards, with `tensorμ` unfolded into its middle crossing). R4: the '
    're-proof and the script are action-mode blocks (`Tests/Demos/R4.lean`, §1.5) and name no '
    'layer. In the re-proof each step names one law: `apply` brings its occurrence together by '
    'exchanges and `apply … under action` collects the scalars it spans, so each law spends only '
    'a header line and a `close` line on bookkeeping; the script names the exchange and the '
    'collection, for the reader (`Mod.scalarRestriction` itself, `smul := …` and its two '
    'fields, is not counted on either side, since Mathlib\'s `where` lines are outside its '
    'regions). The time of `mul_smul` is spent in its `close` over five layers and in the '
    'searches for the exchange and the collection. R5: the '
    're-proofs are shorter than the baselines, and the coherence factorisation of each step costs '
    'more than Mathlib\'s `simp`/`monoidal` there.')

# ---------------------------------------------------------------- source extraction

def read(rel):
    with open(os.path.join(PKG, rel + '.lean'), encoding='utf-8') as fh:
        return fh.read().split('\n')

DECL = r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*' \
       r'(?:theorem|lemma|def|abbrev|instance)\s+{}(?=[\s:({{\[]|$)'

def find_decl(ls, name, rel):
    pat = re.compile(DECL.format(re.escape(name)))
    hits = [i for i, l in enumerate(ls) if pat.match(l)]
    if len(hits) != 1:
        raise SystemExit(f'compare_metrics: {rel}: {len(hits)} declarations named {name}')
    return hits[0]

def decl_end(ls, i):
    """First line after declaration i (next nonblank line at column 0)."""
    j = i + 1
    while j < len(ls) and not (ls[j] and not ls[j][0].isspace()):
        j += 1
    while j > i + 1 and not ls[j - 1].strip():
        j -= 1
    return j

def strip_comment(l):
    return re.sub(r'(^|\s)--.*$', '', l)

def body(rel, name):
    """Proof body lines of `name` in `rel`: after the `:=` (or `where`) ending its statement."""
    ls = read(rel)
    i = find_decl(ls, name, rel)
    end = decl_end(ls, i)
    depth = 0
    for j in range(i, end):
        s = strip_comment(ls[j])
        for m in re.finditer(r'[()\[\]{}]|:=|\bwhere\b', s):
            t = m.group(0)
            if t in '([{': depth += 1
            elif t in ')]}': depth -= 1
            elif depth == 0:
                # a `letI :=`/`haveI :=` of the statement (e.g. the pending instances of
                # `scalarRestriction_hom`) does not end it
                if t == ':=' and re.search(r'\b(?:letI|haveI|let|have)\b[^:]*$', s[:m.start()]):
                    continue
                rest = s[m.end():]
                mode = 'where' if t == 'where' else \
                    'by' if re.match(r'\s*by\b', rest) else 'term'
                rest = re.sub(r'^\s*by\b', '', rest)
                return ([rest] if rest.strip() else []) + ls[j + 1:end], j + 1, mode
    raise SystemExit(f'compare_metrics: {rel}: no `:=` ends the statement of {name}')

def whole(rel, start):
    ls = read(rel)
    text = '\n'.join(ls)
    k = text.find(start)
    if k < 0:
        raise SystemExit(f'compare_metrics: {rel}: `{start}` not found')
    i = text[:k].count('\n')
    return ls[i:decl_end(ls, i)]

def code_text(ls):
    """The code of `ls` as baseline_metrics counts it, trailing comments dropped."""
    out, depth = [], 0
    for l in ls:
        s = l.strip()
        if depth:
            depth += s.count('/-') - s.count('-/'); continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/'); continue
        if not s or s.startswith('--'): continue
        out.append(strip_comment(l))
    return out

def top_level_items(s):
    """Number of comma-separated items of a bracketed list body."""
    depth, n = 0, 1
    for c in s:
        if c in '([{': depth += 1
        elif c in ')]}': depth -= 1
        elif c == ',' and depth == 0: n += 1
    return n if s.strip() else 0

def bracket_list(line, at):
    """The contents of the `[...]` list starting at index `at` of `line`."""
    depth = 0
    for k in range(at, len(line)):
        if line[k] == '[': depth += 1
        elif line[k] == ']':
            depth -= 1
            if depth == 0: return line[at + 1:k]
    return line[at + 1:]

STRUCT = re.compile(r'\b(diagram_exchange|action_exchange|action_scalar_exchange|diagram_expand|'
                    r'action_collect|diagram_convolution|diagram_close|action_close)\b|'
                    r'^\s*(?:(?:lhs|rhs)\s+)?(?:exchange|close|via|collect|reassociate|whisker|'
                    r'focus|slice|convolution)\b')

def moves(ls, mode):
    """(law moves, structural steps, numeric positions, tie-breaks) of a body."""
    law = struct = pos = tie = 0
    code = code_text(ls)
    term = mode == 'term' and not any(re.search(r'\bby\b', l) for l in code)
    for l in code:
        pos += len(re.findall(r'\bslice_(?:lhs|rhs)\b', l))
        diag = re.search(r'\b(diagram_\w+|action_\w+)\b', l)
        block = re.match(r'\s*(?:(?:lhs|rhs)\s+)?(apply|slide|select|exchange|fold|insert|'
                         r'insert_unit|focus|slice)\b', l)
        if diag or block:
            pos += len(re.findall(r'\bat\s+\d+(?:\s*\.\.\s*\d+|\s+\d+)*', l))
            pos += len(re.findall(r'^\s*(?:(?:lhs|rhs)\s+)?select\s+\d', l))
            tie += len(re.findall(r'\bocc\s+\d|#\d|\bincluding\b', l))
        struct += len(STRUCT.findall(l))
        for m in re.finditer(r'\b(diagram_rw|action_rw|action_scalar_rw|rw)\b[^\[]*\[', l):
            law += top_level_items(bracket_list(l, m.end() - 1))
        law += len(re.findall(r'\b(diagram_insert|diagram_slide|diagram_contract_antipode|'
                              r'diagram_exact)\b', l))
        if re.match(r'\s*(?:(?:lhs|rhs)\s+)?(apply|slide|fold|insert|insert_unit)\b', l): law += 1
        if re.match(r'\s*exact\b', l): law += 1
    if term: law += 1
    return dict(law=law, struct=struct, pos=pos, tie=tie)

def measure_part(rel, name):
    b, line, mode = body(rel, name)
    m = bm.metrics(b)
    mv = moves(b, mode)
    return dict(file=rel + '.lean', decl=name, line=line, mode=mode, code=m['code_lines'],
                tokens=m['tokens'], **mv)

# ---------------------------------------------------------------- measurement (--measure)

def lean_ns(rel):
    for l in read(rel):
        m = re.match(r'namespace\s+(\S+)', l)
        if m: return m.group(1)
    return ''

def timings(rel, runs):
    """`elaborating proof of` times (seconds, minimum over runs) for every declaration of rel."""
    best = {}
    for _ in range(runs):
        tmp = tempfile.mkdtemp(prefix='compare.', dir='/var/tmp')
        try:
            out = subprocess.run(['lake', 'env', 'lean', '-Dtrace.profiler=true',
                                  '-Dtrace.profiler.threshold=0', rel + '.lean'], cwd=PKG,
                                 capture_output=True, text=True, env=dict(os.environ, TMPDIR=tmp))
        finally:
            for f in os.listdir(tmp):
                os.remove(os.path.join(tmp, f))
            os.rmdir(tmp)
        for l in (out.stdout + out.stderr).split('\n'):
            m = re.search(r'\[([0-9.]+)\] ✅️ elaborating proof of (\S+)', l)
            if m:
                k, v = m.group(2), float(m.group(1))
                best[k] = min(v, best.get(k, v))
    return best

def citations(text):
    n = 0
    for m in re.finditer(r'\b(?:rw|simp_rw|simp only|simp|simpa only|simpa)\s*\[', text):
        n += top_level_items(bracket_list(text, m.end() - 1))
    n += len(re.findall(r'\b(?:exact|apply)\s+[A-Za-z_]', text))
    return n

def measure(runs, only=()):
    man = json.load(open(MANIFEST, encoding='utf-8'))
    mathlib = os.path.join(PKG, '.lake', 'packages', 'mathlib')
    rev = subprocess.run(['git', '-C', mathlib, 'rev-parse', 'HEAD'], capture_output=True,
                         text=True, check=True).stdout.strip()
    if rev != man['mathlib_revision']:
        raise SystemExit(f'compare_metrics: Mathlib package at {rev}, manifest at '
                         f'{man["mathlib_revision"]}')
    cit = {}
    for e in man['entries']:
        ls = open(os.path.join(mathlib, e['source']['file']), encoding='utf-8').read().split('\n')
        a, b = e['source']['proof_body_lines']
        cit[e['baseline']['declaration']] = citations('\n'.join(code_text(ls[a - 1:b])))
    files = {e['baseline']['file'][len('diagram/'):-len('.lean')] for e in man['entries']}
    for parts in REPROOFS.values(): files |= {r for r, _ in parts}
    for base, parts in DERIVED.values(): files |= {r for r, _ in base + parts}
    for parts in DEMOS.values(): files |= {r for r, _ in parts}
    for b, _ in DERIVED.values():
        for r, n in b:
            cit[lean_ns(r) + '.' + n] = citations('\n'.join(code_text(body(r, n)[0])))
    time = {}
    if only:
        # Re-time only the given files (new scripts); keep the other measurements.
        old = json.load(open(INPUTS, encoding='utf-8'))
        time = {k: v for k, v in old['elab_ms'].items()
                if not any(k.startswith(lean_ns(r) + '.') for r in only)}
        files = set(only)
    for rel in sorted(files):
        print(f'compare_metrics: timing {rel} ({runs} runs)', file=sys.stderr)
        time.update({k: round(v * 1000) for k, v in timings(rel, runs).items()})
    data = dict(runs=runs, note='elaboration ms, minimum over the runs; baseline citations',
                elab_ms=dict(sorted(time.items())), baseline_citations=dict(sorted(cit.items())))
    with open(INPUTS, 'w', encoding='utf-8') as fh:
        json.dump(data, fh, ensure_ascii=False, indent=1)
        fh.write('\n')

# ---------------------------------------------------------------- the document

def fmt_ms(v):
    return '—' if v is None else str(v)

def render():
    man = json.load(open(MANIFEST, encoding='utf-8'))
    inp = json.load(open(INPUTS, encoding='utf-8'))
    T, CIT = inp['elab_ms'], inp['baseline_citations']
    missing = []

    def part_row(p):
        # A structure-instance body (`where`) has no `elaborating proof of` node: its fields
        # are the separately timed laws.
        k = lean_ns(p['file'][:-5]) + '.' + p['decl']
        if k not in T and p['mode'] != 'where': missing.append(k)
        p['ms'] = T.get(k)
        return p

    def total(ps):
        r = {k: sum(p[k] for p in ps) for k in ('code', 'tokens', 'pos', 'tie', 'law', 'struct')}
        r['ms'] = sum(p['ms'] or 0 for p in ps)
        return r

    base = {}
    for e in man['entries']:
        key = e['baseline']['declaration'][len('DiagramTests.MathlibProofs.'):]
        m = e['metrics']
        base[key] = dict(id=e['id'], decl=e['mathlib_declaration'][len('CategoryTheory.'):],
                         src=f"{e['source']['file'].split('Monoidal/')[1]}:"
                             f"{e['source']['proof_body_lines'][0]}–"
                             f"{e['source']['proof_body_lines'][1]}",
                         code=m['code_lines'], tokens=m['tokens'],
                         slices=m['slice_lhs'] + m['slice_rhs'],
                         cit=CIT.get(e['baseline']['declaration']),
                         ms=T.get(e['baseline']['declaration']))
        if e['baseline']['declaration'] not in T: missing.append(e['baseline']['declaration'])
    for k in REPROOFS:
        if k not in base: raise SystemExit(f'compare_metrics: {k} is not a manifest region')

    L = []
    w = L.append
    w('# Proof comparison: Mathlib baselines, diagram re-proofs and readable scripts')
    w('')
    w('Generated by `diagram/Tests/MathlibProofs/tools/compare_metrics.py` (do not edit; CI runs '
      '`--check`). PLAN §11.1 item 6 and §10.2 M2.')
    w('')
    w(f"- Mathlib `{man['mathlib_revision']}`, Lean `{man['lean']}`. Baseline counts are R0's "
      '(`Tests/MathlibProofs/manifest.json`, `baseline_metrics.py`); the re-proofs are counted '
      'from their Lean sources with the same function.')
    w('- **Lines**: nonblank code lines of the proof body (statement, docstring and comments '
      'excluded). **Tok**: tokens, trailing comments dropped. **Pos**: positional selectors, '
      'i.e. `slice_lhs`/`slice_rhs` plus every numeric layer position (`at i j`, `at i..j`) of '
      'a diagram step; **tie**: occurrence tie-breaks (`occ n`, `#k`, `including t`). '
      '**Moves**: steps that cite a law or hypothesis; **str**: structural steps (exchange, '
      'expand, collect, convolution reduction, close, `via`). **Cit**: lemma names cited by the '
      "baseline's `rw`/`simp` lists and `exact`/`apply` (mostly structural bookkeeping).")
    w(f"- **ms**: `elaborating proof of <decl>` (`lake env lean -Dtrace.profiler=true`), minimum "
      f"of {inp['runs']} runs, baseline and re-proof measured in the same session on "
      f"{man['machine'].split(';')[0]}; it excludes statement elaboration, kernel checking and "
      'the file header.')
    w('- Re-proof files: `diagram/Tests/Reproofs/`; readable scripts: `diagram/Tests/Demos/`. '
      'Target-specific helpers are listed under their target and included in its totals; '
      'shared template cost is in §1.3.')
    w('')
    w('## 1. Like proof regions')
    w('')
    w('### 1.1 Baseline and re-proof')
    w('')
    w('| ID | Mathlib declaration (body) | Lines | Tok | Slices | Cit | ms | Re-proof (helpers indented) '
      '| Lines | Tok | Pos / tie | Moves / str | ms |')
    w('|---|---|---:|---:|---:|---:|---:|---|---:|---:|---|---|---:|')
    per_id, rows_by_key = {}, {}
    for key, parts in REPROOFS.items():
        b = base[key]
        ps = [part_row(measure_part(r, n)) for r, n in parts]
        rows_by_key[key] = (b, ps)
        per_id.setdefault(b['id'], []).append((b, ps))
        for i, p in enumerate(ps):
            left = (f"| {b['id']} | `{b['decl']}` ({b['src']}) | {b['code']} | {b['tokens']} | "
                    f"{b['slices']} | {fmt_ms(b['cit'])} | {fmt_ms(b['ms'])} ") if i == 0 \
                else '| | | | | | | '
            name = ('`' if i == 0 else '&nbsp;&nbsp;↳ `') + p['decl'] + '`'
            w(left + f"| {name} ({p['file'].split('/')[-1]}:{p['line']}) | {p['code']} | "
                     f"{p['tokens']} | {p['pos']} / {p['tie']} | {p['law']} / {p['struct']} | "
                     f"{fmt_ms(p['ms'])} |")
    w('')
    w('### 1.2 Totals per target, and the two long helpers')
    w('')
    w('| Target | Baseline lines | Tok | Slices | ms | Re-proof lines (incl. helpers) | Tok | Pos | '
      'Moves | ms | Lines saved |')
    w('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')

    def total_row(label, pairs):
        bl = sum(b['code'] for b, _ in pairs); bt = sum(b['tokens'] for b, _ in pairs)
        bs = sum(b['slices'] for b, _ in pairs)
        bms = [b['ms'] for b, _ in pairs]
        bms = None if None in bms else sum(bms)
        r = total([p for _, ps in pairs for p in ps])
        saved = f"{round(100 * (bl - r['code']) / bl)}%" if bl else '—'
        w(f"| {label} | {bl} | {bt} | {bs} | {fmt_ms(bms)} | {r['code']} | {r['tokens']} | "
          f"{r['pos']} | {r['law']} | {fmt_ms(r['ms'])} | {saved} |")
        return bl, r, bms

    allpairs, regress = [], []
    for i, pairs in per_id.items():
        bl, r, bms = total_row(i, pairs); allpairs += pairs
        why = []
        if r['code'] > bl: why.append(f"{r['code']} lines against {bl}")
        if r['pos']: why.append(f"{r['pos']} numeric layer position(s)")
        if bms is not None and r['ms'] > bms: why.append(f"{r['ms']} ms against {bms}")
        if why: regress.append(f"{i} ({', '.join(why)})")
    total_row('**R1–R8**', allpairs)
    lb, lr, _ = total_row('**`mul_antipode₂` + `antipode_comul₂`**', [rows_by_key[k] for k in LONG])
    w('')
    ok = lr['code'] <= lb / 2
    w('**Line counts are a comparison, not a target.** A re-proof is written to be read; it is '
      'not shortened at the cost of clarity, and being longer than Mathlib is recorded below, '
      'not refused.')
    w('')
    w(f"**The 50% design goal (§11.1 item 6).** The two long helper bodies take {lb} code lines and "
      f"{sum(rows_by_key[k][0]['slices'] for k in LONG)} positional slices in Mathlib and "
      f"{lr['code']} lines with {lr['pos']} positional selectors as re-proofs: "
      f"{round(100 * (lb - lr['code']) / lb)}% fewer lines, so the design goal "
      f"{'is met' if ok else 'is **not** met'}. "
      'The saving is not hidden in an opaque tactic: each remaining step is one named law in '
      'the direction of its Lean theorem, or a `via` step that writes out the picture a run of '
      'braided structural moves (naturality of crossings, hexagons, crossings with units) '
      'reaches, checked by `decide braided`; and the structural bookkeeping '
      'that the baseline spells out (`slice_lhs` ranges, `Category.assoc`, `whisker_exchange`, '
      '`tensorHom_def`) is done by the checked coherence factorisation of every step. The '
      'shared cost of that machinery is in §1.3; it is not counted against any one proof.')
    w('')
    w('**Longer or slower than the baseline (§11.1 item 6 records these).** '
      + ('; '.join(regress) if regress else 'none') + '. ' + REGRESSION_NOTE)
    w('')
    w('### 1.3 Shared template cost (not in any target total)')
    w('')
    w('| Declaration | File | Code lines | Tokens | Used by |')
    w('|---|---|---:|---:|---|')
    sl = st = 0
    for rel, start, label, used in SHARED:
        ls = whole(rel, start)
        m = bm.metrics(ls)
        sl += m['code_lines']; st += m['tokens']
        w(f"| `{label}` | `diagram/{rel}.lean` | {m['code_lines']} | {m['tokens']} | {used} |")
    w(f'| **total** | | {sl} | {st} | |')
    w('')
    w('The layer engine itself (reification, coherence factorisation, `rewriteAuto`, the block '
      'elaborator) is general infrastructure (`Diagram/Conventional/*`, `Diagram/Tactic/*`) used '
      'by every template, and is not counted here.')
    w('')
    w('### 1.4 Derived tests (no Mathlib declaration)')
    w('')
    w('| Test | Baseline (R0, local) lines | Tok | ms | Re-proof parts | Lines | Tok | Pos | Moves | ms |')
    w('|---|---:|---:|---:|---|---:|---:|---:|---:|---:|')
    for k, (bparts, rparts) in DERIVED.items():
        bb = [part_row(measure_part(r, n)) for r, n in bparts]
        rr = [part_row(measure_part(r, n)) for r, n in rparts]
        B, R = total(bb), total(rr)
        w(f"| {k} | {B['code']} | {B['tokens']} | {fmt_ms(B['ms'])} | "
          f"{', '.join('`' + p['decl'] + '`' for p in rr)} | {R['code']} | {R['tokens']} | "
          f"{R['pos']} | {R['law']} | {fmt_ms(R['ms'])} |")
    w('')
    w('The derived baselines are one-line term proofs that call the R0 copies of R4 and of '
      '`left_inv_eq_right_inv`; the re-proofs instead rebuild the morphism law (braided module) '
      'and the inverse argument (uniqueness) as diagram moves, so they are longer by design.')
    w('')
    w('### 1.5 Readable scripts (`diagram conventional` blocks)')
    w('')
    w('| ID | Declaration | Baseline lines / slices | Re-proof lines / pos | Script | Lines | Tok '
      '| Pos / tie | Moves / str | ms |')
    w('|---|---|---|---|---|---:|---:|---|---|---:|')
    for key, parts in DEMOS.items():
        if key in DERIVED:
            bparts, rparts = DERIVED[key]
            bb = total([part_row(measure_part(r, n)) for r, n in bparts])
            b = dict(id=key, decl=None, code=bb['code'], slices=0)
            rps = [part_row(measure_part(r, n)) for r, n in rparts]
        else:
            b, rps = rows_by_key[key]
        R = total(rps)
        for p in [part_row(measure_part(r, n)) for r, n in parts]:
            w(f"| {b['id']} | `{b['decl'] or p['decl']}` | {b['code']} / {b['slices']} | {R['code']} / "
              f"{R['pos']} | `{p['file'].split('/')[-1]}`:{p['line']} | {p['code']} | "
              f"{p['tokens']} | {p['pos']} / {p['tie']} | {p['law']} / {p['struct']} | "
              f"{fmt_ms(p['ms'])} |")
    w('')
    w('A script counts its `diagram conventional using …` header lines and one line per step, '
      'including `close`; it replaces the layer tactics of the re-proof by the grammar of '
      '`docs/Syntax.md` §1, with no numeric layer range. R4 uses the action-mode commands '
      '(`exchange f… past`, `reassociate action`, `collect scalars f f`, `… under action`) of '
      'the §8.4 sketch; R3 is one block whose `convolution inverses around f` has the cases '
      '`left` and `right`, each folding `f` through `Δ` or `μ` by `fold`. `Pos / tie` counts the `#k` '
      'tie-breaks (R6 `mul_antipode₂`: `apply (MonObj.mul_assoc A) #1`; R7 `antipode_comul₂`: '
      '`at (Δ[A] ≫ A ◁ Δ[A]) #2`). R1 and the uniqueness test insert material whose source has '
      'no layers by the block step `insert … above/below (t)` (a named pattern). Outside the '
      'blocks the braided module restates its self-action goal with the action operations by '
      'one `show` line before its action-mode block. The '
      'braided module rows include its two definitional unfoldings of the tensor monoid '
      '(`tensor_one_def`, `tensor_mul_def`); the R5 morphism laws it uses are counted under R5.')
    w('')
    w('## 2. Reader checklist (§11.1 item 6)')
    w('')
    w('Each line is the step a reader should find; the theorem is the one the step cites (for '
      '`diagram_contract_antipode`, the one it selects).')
    w('')
    w('| Question | Item | Script line | Theorem |')
    w('|---|---|---|---|')
    for q, item, rel, text, thm in CHECKLIST:
        w(f"| {q} | {item} | `{rel.split('/', 1)[1]}.lean:{locate(rel, text)}` | `{thm}` |")
    w('')
    if missing:
        raise SystemExit('compare_metrics: no timing for ' + ', '.join(sorted(set(missing))) +
                         '; run with --measure')
    return '\n'.join(L) + '\n'

# Line links in the reader walkthroughs (docs/reader-trial/*.md): every `[…](path#Ln)` is followed
# by the line's text in backticks, which must occur in line n of the file.
WALK = os.path.join(ROOT, 'docs', 'reader-trial')
LINK = re.compile(r'\]\(([^)#\s]+)#L(\d+)\)(\s*`([^`]+)`)?')

def check_walkthroughs():
    errs, n = [], 0
    for name in sorted(os.listdir(WALK)) if os.path.isdir(WALK) else []:
        if not name.endswith('.md'):
            continue
        md = os.path.join(WALK, name)
        text = open(md, encoding='utf-8').read()
        for m in LINK.finditer(text):
            n += 1
            target = os.path.normpath(os.path.join(WALK, m.group(1)))
            k, quote = int(m.group(2)), m.group(4)
            where = f'docs/reader-trial/{name}: {m.group(1)}#L{k}'
            if quote is None:
                errs.append(f'{where}: no quoted line text after the link')
                continue
            if not os.path.isfile(target):
                errs.append(f'{where}: no such file')
                continue
            lines = open(target, encoding='utf-8').read().split('\n')
            if k > len(lines) or quote not in lines[k - 1]:
                errs.append(f'{where}: line does not contain {quote!r}')
    if errs:
        sys.exit('compare_metrics: stale walkthrough line links\n  ' + '\n  '.join(errs))
    return n

def main():
    args = sys.argv[1:]
    if args[:1] == ['--measure']:
        measure(int(args[1]) if len(args) > 1 else 3,
                tuple(a[:-len('.lean')] if a.endswith('.lean') else a for a in args[2:]))
    doc = render()
    if args[:1] == ['--check']:
        cur = open(OUT, encoding='utf-8').read() if os.path.exists(OUT) else ''
        if cur != doc:
            sys.exit('compare_metrics: docs/ProofComparison.md is stale; regenerate with '
                     '`python3 -I Tests/MathlibProofs/tools/compare_metrics.py` (from diagram/)')
        print('compare_metrics: docs/ProofComparison.md is up to date')
        print(f'compare_metrics: {check_walkthroughs()} walkthrough line links are current')
        return
    with open(OUT, 'w', encoding='utf-8') as fh:
        fh.write(doc)

if __name__ == '__main__':
    main()
