#!/usr/bin/env python3
"""Recompute Tests/MathlibProofs/manifest.json (R0 benchmark baselines, PLAN.md §8.4, §11.1).

Usage (from diagram/):
  python3 -I Tests/MathlibProofs/tools/baseline_metrics.py MATHLIB_GIT_DIR [TIMING_FILE]

* Sources are read with `git show <rev>:<path>` from MATHLIB_GIT_DIR (needs full history for blame).
* Regions (declaration and proof-body line ranges at the pin) are in tools/regions.json.
* TIMING_FILE: concatenated output of
    lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=0 <copy of test file>
  for each test file, with the `#guard_msgs in` lines removed from the copies; the
  `elaborating proof of <decl>` trace nodes are read.
Code lines: nonblank lines that are not full-line `--` comments or inside `/- -/` blocks;
trailing ` -- ...` comments are removed before tokenizing. Tokens: the TOK regex below.
"""
import json, re, subprocess, sys, os

REV = '3b556f815b813d7d43e156c4ffc2c07abb413ce0'
PLAN_PIN = '59eeb892afd065d2c2235b764388c2ea2f47e00b'
PLAN_SHIFT = 3  # plan-pin line = our line + 3 for every target file (only drift: 3 header lines)
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, '..', 'manifest.json')
TOK = re.compile(r"[A-Za-z_\u0370-\u03ff\u1d00-\u1dbf\u2100-\u214f][\w'!?\u2080-\u209c\u0370-\u03ff.]*|\d+|\S")
CT = 'CategoryTheory.'

def metrics(ls):
    code, depth = [], 0
    for l in ls:
        s = l.strip()
        if depth:
            depth += s.count('/-') - s.count('-/'); continue
        if s.startswith('/-'):
            depth = s.count('/-') - s.count('-/'); continue
        if not s or s.startswith('--'): continue
        code.append(re.sub(r'\s--.*$', '', l))
    t = '\n'.join(code)
    w = lambda p: len(re.findall(p, t, flags=re.M))
    return dict(lines=len(ls), nonblank=sum(1 for l in ls if l.strip()), code_lines=len(code),
        tokens=len(TOK.findall(t)), slice_lhs=w(r'\bslice_lhs\b'), slice_rhs=w(r'\bslice_rhs\b'),
        simp=w(r'\bsimp\b(?!_)'), simp_only=w(r'\bsimp only\b'), simpa=w(r'\bsimpa\b'),
        simp_rw=w(r'\bsimp_rw\b'), dsimp=w(r'\bdsimp\b'), rw=w(r'\brw\b'), calc_steps=w(r'^\s*_ ='),
        monoidal=w(r'\bmonoidal\b(?!_)'), coherence=w(r'\b(coherence|monoidal_coherence)\b'),
        conv=w(r'\bconv\b'))

def blame(repo, f, a, b):
    out = subprocess.run(['git', '-C', repo, 'blame', '-w', '-M', '-C', '-C', '--line-porcelain',
        '-L', f'{a},{b}', REV, '--', f], capture_output=True, text=True, check=True).stdout
    res, c, au = {}, None, None
    for l in out.split('\n'):
        m = re.match(r'^([0-9a-f]{40}) ', l)
        if m: c = m.group(1)[:11]
        elif l.startswith('author '): au = l[7:]
        elif l.startswith('summary '):
            k = (au, c, l[8:]); res[k] = res.get(k, 0) + 1
    return [dict(author=k[0], commit=k[1], summary=k[2], lines=v)
            for k, v in sorted(res.items(), key=lambda kv: -kv[1])]

def main():
    repo = sys.argv[1]
    timing = {}
    if len(sys.argv) > 2:
        for l in open(sys.argv[2]):
            m = re.search(r'\[([0-9.]+)\] ✅️ elaborating proof of (\S+)', l)
            if m: timing[m.group(2)] = float(m.group(1))
    cfg = json.load(open(os.path.join(HERE, 'regions.json')))
    cache, entries = {}, []
    for r in cfg['regions']:
        path = 'Mathlib/CategoryTheory/Monoidal/' + r['file']
        if path not in cache:
            cache[path] = subprocess.run(['git', '-C', repo, 'show', f'{REV}:{path}'],
                capture_output=True, text=True, check=True).stdout.split('\n')
        ls = cache[path]; a = r['stmt'][0]; b0, b1 = r['body']
        local = 'DiagramTests.MathlibProofs.' + r['baseline']
        entries.append(dict(id=r['id'], mathlib_declaration=r['decl'],
            source=dict(file=path, revision=REV, decl_lines=[a, b1], proof_body_lines=[b0, b1],
                        plan_pin=PLAN_PIN, plan_pin_lines=[a + PLAN_SHIFT, b1 + PLAN_SHIFT]),
            baseline=dict(file='diagram/Tests/MathlibProofs/' + cfg['files'][r['id']] + '.lean',
                          declaration=local),
            metrics=metrics(ls[b0 - 1:b1]), elaboration_seconds=timing.get(local),
            blame=blame(repo, path, a, b1)))
    derived = cfg['derived']
    for d in derived:
        d['elaboration_seconds'] = {n: timing.get(n) for n in d['declarations']}
    man = dict(schema='r0-mathlib-baselines/1', mathlib_revision=REV, plan_pin=PLAN_PIN,
        lean='v4.38.0-rc2', drift_note=cfg['drift_note'], machine=cfg['machine'],
        denylists={k: [CT + x for x in v] for k, v in cfg['denylists'].items()},
        entries=entries, derived=derived)
    json.dump(man, open(OUT, 'w'), ensure_ascii=False, indent=1)
    open(OUT, 'a').write('\n')

if __name__ == '__main__':
    main()
