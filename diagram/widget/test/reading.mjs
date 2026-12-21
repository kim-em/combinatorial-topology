// Reading copies of original Mathlib proofs for the proof-reader tests: the exact source lines of
// the pinned Mathlib file (read from .lake/packages/mathlib, never modified), under a header that
// imports the reader.  Written to test/out/ (gitignored).
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { dirname, join } from 'node:path'

const here = dirname(fileURLToPath(import.meta.url))
const pkg = join(here, '..', '..')

/** The reading copies of the original Mathlib proofs: the exact source lines of the pinned
 * Mathlib file, under a header that imports the reader.  The originals are never edited. */
export function readingCopy(name, rel, from, to, header) {
  const src = readFileSync(join(pkg, '.lake', 'packages', 'mathlib', rel), 'utf8').split('\n')
  const body = src.slice(from - 1, to).join('\n')
  const out = join(here, 'out', `Read${name}.lean`)
  mkdirSync(join(here, 'out'), { recursive: true })
  writeFileSync(out, `${header}\n-- verbatim: ${rel}:${from}-${to} (Mathlib pin)\n${body}\n\nend Diagram.Read.${name}\n`)
  return { file: out, body }
}

export const READ_R1 = ['R1', 'Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean', 272, 297, `import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Diagram.Widget
show_panel_widgets [Diagram.Widget.DiagramReader]
open CategoryTheory Category MonoidalCategory BraidedCategory
namespace Diagram.Read.R1
universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]`]
export const READ_R3 = ['R3', 'Mathlib/CategoryTheory/Monoidal/Hopf_.lean', 85, 114, `import Mathlib.CategoryTheory.Monoidal.Hopf_
import Diagram.Widget
show_panel_widgets [Diagram.Widget.DiagramReader]
open CategoryTheory MonoidalCategory HopfObj
open scoped MonObj ComonObj HopfObj
namespace Diagram.Read.R3
universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory C]`]

