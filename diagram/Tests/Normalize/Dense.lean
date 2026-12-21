import Diagram.Theory.Normalize.DenseNF
import Diagram.Theory.Normalize.DenseIdem
import Diagram.Theory.Normalize.DenseReflection
import Tests.Normalize.Oracle

/-!
# Tests.Normalize.Dense — the dense 2-diagram adapter

A one-cospan dense 2-diagram `r₀ → s₀ ← r₁` in `Z(Z(Bool))`.  Every fibre is the
weak unit on `true`, and every leg is the identity zigzag map.  With identity
components everything normalises away.  A single non-identity singular component
on the forward leg pins the singular of `r₀`.  The forward closure then also
retains its image in `s₀`, but not the singular of `r₁`.
-/

namespace Tests.Normalize

open Diagram.Theory.Shape Diagram.Theory.Normalize Diagram.Theory.Normalize.Dense

abbrev W : Zigzag PB := Zigzag.weakUnit (L := PB) true

/-- The identity leg on `W`, with singular component `c`. -/
abbrev leg (c : Bool × Bool) : ZMap PB where
  dom := W
  cod := W
  sing := id
  reg := id
  singC _ := c
  regC _ := (true, true)

abbrev dense (c : Bool × Bool) : D2 PB where
  len := 1
  reg _ := W
  sing _ := W
  fwd _ := leg c
  bwd _ := leg (true, true)

theorem typed_dense (c : Bool × Bool) : Typed (dense c) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! Positions `r₀ = 0`, `s₀ = 1`, `r₁ = 2`; each fibre has one singular.
Identity components: no pins, everything is deleted. -/
example : (normalizeD (dense (true, true)) (typed_dense _)).ret ⟨0, by decide⟩ ⟨0, by decide⟩ = false := by decide
example : (normalizeD (dense (true, true)) (typed_dense _)).ret ⟨1, by decide⟩ ⟨0, by decide⟩ = false := by decide
example : (normalizeD (dense (true, true)) (typed_dense _)).ret ⟨2, by decide⟩ ⟨0, by decide⟩ = false := by decide

/-! A non-identity component on `fwd₀` at the singular of `r₀`. -/
example : pin (dense (false, true)) ⟨0, by decide⟩ 0 = true := by decide
example : (normalizeD (dense (false, true)) (typed_dense _)).ret ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide
example : (normalizeD (dense (false, true)) (typed_dense _)).ret ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide
example : (normalizeD (dense (false, true)) (typed_dense _)).ret ⟨2, by decide⟩ ⟨0, by decide⟩ = false := by decide

/-- The normalised diagram keeps the component at the retained singular. -/
example : (((nfD (dense (false, true)) (typed_dense _)).fwd ⟨0, by decide⟩).singC ⟨0, by decide⟩ :
    Bool × Bool) = (false, true) := by
  rfl

/-! Stage 2.  With identity components every fibre normalises to the empty zigzag and
both legs to identities, so stage 2 deletes the base singular.  With the pinned
component the base singular survives. -/
example : (nfFull (dense (true, true)) (typed_dense _)).len = 0 := by decide
example : (nfFull (dense (false, true)) (typed_dense _)).len = 1 := by decide

/-! Idempotence, checked by evaluation (`Dense.nfFull_idem` proves it in general). -/
example : nfFull (nfFull (dense (false, true)) (typed_dense _))
    (typed_tgt _ (typed_nfD _ (typed_dense _))) = nfFull (dense (false, true)) (typed_dense _) := by
  decide
example : nfD (nfD (dense (false, true)) (typed_dense _)) (typed_nfD _ _) =
    nfD (dense (false, true)) (typed_dense _) := by
  decide

/-! The counterexample to dense composite terminality: stage 1 deletes the singular of
`r₀` (unpinned) and keeps that of `s₀` (forced by the pin at `r₁` through `bwd₀`), so
base singular `0` is not trivial after stage 1 and survives stage 2; keeping all of
the top makes it trivial. -/
example : (normalizeD Dense.Example.D Dense.Example.typed).ret ⟨0, by decide⟩ ⟨0, by decide⟩ = false := by
  decide
example : (normalizeD Dense.Example.D Dense.Example.typed).ret ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
  decide
example : (nfFull Dense.Example.D Dense.Example.typed).len = 2 := by decide
example : ¬ ∃ T : DenseC Dense.Example.D Dense.Example.typed, IsTop T := Dense.Example.no_isTop

end Tests.Normalize
