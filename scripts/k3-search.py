#!/usr/bin/env python3
"""K3 gate (iii): bounded counterexample search for `LocalTyped → hcCheck` (docs-notes/K3-collapse.md §5).

Writes a Lean file that evaluates, for every composite 2-cell of K1's monoid with at most three
layers of at most three atoms from {f, m, e} and widths at most three, the K0 check, H's
typechecker `hcCheck`, K2's `checkLocal`, and the time of each.  Run it from `diagram/`:

    python3 ../scripts/k3-search.py /var/tmp/k3s.lean
    systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0 lake env lean /var/tmp/k3s.lean

Every output line is `expr|K0 b|H b|K2 b|tH ms|tK ms`.  A counterexample to gate (iii) is a line
with `K2 true` and `H false`; one to gate (ii) has `H true` and `K2 false`.
"""
import itertools
import sys

ATOMS = {'f': (1, 1), 'm': (2, 1), 'e': (0, 1)}
LAYERS, DEPTH, WIDTH = 3, 3, 3

layers = []
for n in range(1, LAYERS + 1):
    for t in itertools.product(ATOMS, repeat=n):
        s = sum(ATOMS[a][0] for a in t)
        g = sum(ATOMS[a][1] for a in t)
        if s <= WIDTH and g <= WIDTH:
            layers.append((' '.join(t), s, g))

exprs = set()


def rec(stack, tgt):
    if stack:
        exprs.add(' ; '.join('(' + l + ')' for l in stack))
    if len(stack) == DEPTH:
        return
    for l, s, g in layers:
        if not stack or s == tgt:
            rec(stack + [l], g)


rec([], 0)

HEADER = '''import Diagram.Collapse.Check
import Diagram.Tactic.Internal
open Diagram.Internal Diagram.Typing Diagram.Core Diagram.Collapse
diagram_signature Mon where
  object x
  arrow f : x -> x
  cell m : f f => f
  cell e : id x => f
  cell assoc : (m f) ; m => (f m) ; m
def rep (nm : String) {n : Nat} (d : Diag n) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let h := hcCheck Mon n d
  let t1 ← IO.monoNanosNow
  let k := checkLocal Mon n d
  let t2 ← IO.monoNanosNow
  IO.println s!"{nm}|K0 {isOk (d.check Mon.sig)}|H {h}|K2 {k}|tH {(t1-t0)/1000000}|tK {(t2-t1)/1000000}"
'''

with open(sys.argv[1], 'w') as out:
    out.write(HEADER)
    for e in sorted(exprs, key=len):
        out.write(f'#eval rep "{e}" (diagram% Mon ({e}))\n')
    out.write('#eval rep "assoc" Mon.assoc\n')
    for d in ['Diag.weakUnit Mon.f', 'Diag.identity Mon.m', 'Diag.weakUnit Mon.m', 'Diag.weakUnit Mon.e']:
        out.write(f'#eval rep "{d}" ({d})\n')
print(len(exprs), 'composites written to', sys.argv[1])
