module

public import Diagram.Internal.Build
public import Diagram.Internal.Walk

/-!
# Diagram.Internal.Cell — checked presentations, diagrams and cells

* `CheckedPres` — a presentation with its compiled signature and atomic cones, and a
  kernel-checkable proof that they are what `Presentation.compile` computes.
* `IDiag P n` — a well-formed `n`-diagram over `P` (judgment `WellFormed`, Conventions §8).
* `Cell P k s t` — a checked `k`-diagram with prescribed boundaries: for `k = n + 1`,
  `s t : Diag n` are its source and target; dimension zero (`Cell P 0 () ()`) is a point.
  This is the `Cell` judgment's *derivation* form for the free presentation: the code is a
  witness, its validity and boundaries are proved.

The operations are total functions on codes (`Diagram.Internal.Build`).  Identity and
composition carry proofs (`Cell.identity`, `Cell.comp`, using the walk lemmas below);
attachment and whiskering are checked dynamically (`Cell.attach?`, …) and return `none` when
the result fails `Diag.check`, never an unchecked cell.
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core

/-- A presentation together with its compiled signature and atomic double cones. -/
structure CheckedPres where
  pres : Presentation
  sig : Signature
  cones : List (Option (Σ n, Diag n))
  valid : (pres.compile.map fun c => (c.sig, c.diags)) = .ok (sig, cones)

/-- A well-formed `n`-diagram over `P`. -/
structure IDiag (P : CheckedPres) (n : Nat) where
  code : Diag n
  ok : isOk (code.check P.sig) = true

/-- Boundary data of a `k`-cell. -/
def Cell.Bdry : Nat → Type
  | 0 => Unit
  | n + 1 => Diag n

/-- Does a `k`-diagram have the prescribed boundaries? -/
def Cell.hasBdry (sig : Signature) : (k : Nat) → Diag k → Cell.Bdry k → Cell.Bdry k → Bool
  | 0, _, _, _ => true
  | n + 1, d, s, t =>
    decide (d.src = (show Diag n from s)) && decide (d.tgt sig = .ok (show Diag n from t))

/-- A checked `k`-cell `s ⇒ t` of a presentation. -/
structure Cell (P : CheckedPres) (k : Nat) (s t : Cell.Bdry k) where
  code : Diag k
  ok : isOk (code.check P.sig) = true
  bdry : Cell.hasBdry P.sig k code s t = true

namespace Cell

variable {P : CheckedPres}

/-- Forget the boundary. -/
def toIDiag {k : Nat} {s t : Cell.Bdry k} (c : Cell P k s t) : IDiag P k := ⟨c.code, c.ok⟩

/-- A cell from a code, if it checks. -/
def ofCode? (P : CheckedPres) (k : Nat) (s t : Cell.Bdry k) (d : Diag k) : Option (Cell P k s t) :=
  if h₁ : isOk (d.check P.sig) = true then
    if h₂ : Cell.hasBdry P.sig k d s t = true then some ⟨d, h₁, h₂⟩ else none
  else none

end Cell

/-! ## Proved constructors -/

section Proofs

variable {sig : Signature}

theorem isOk_unit_iff (x : Except CoreError Unit) : isOk x = true ↔ x = .ok () := by
  cases x <;> simp [isOk]

/-- The target of a code is the end of its walk. -/
theorem Diag.tgt_eq_walkEnd {n : Nat} (d : Diag (n + 1)) :
    d.tgt sig = walkEnd (ops sig n) d.src d.cospans := by
  have h := slicesAux_getLast (ops sig n) (show DiagN (Diag n) (Rew n) from d).source
    (show DiagN (Diag n) (Rew n) from d).cospans
  simp only [Diag.tgt, Diag.slices, Diag.src] at h ⊢
  rcases hs : slicesAux (ops sig n) (show DiagN (Diag n) (Rew n) from d).source
      (show DiagN (Diag n) (Rew n) from d).cospans with e | sl
  · rw [hs] at h
    rcases hw : walkEnd (ops sig n) (show DiagN (Diag n) (Rew n) from d).source
      (show DiagN (Diag n) (Rew n) from d).cospans <;> rw [hw] at h <;>
      simp_all [Except.map, bind, Except.bind]
  · rw [hs] at h
    have hne := slicesAux_ne_nil _ hs
    rcases hw : walkEnd (ops sig n) (show DiagN (Diag n) (Rew n) from d).source
      (show DiagN (Diag n) (Rew n) from d).cospans with e | t <;> rw [hw] at h <;>
      simp only [Except.map, reduceCtorEq, Except.ok.injEq] at h
    simp [bind, Except.bind, h, pure, Except.pure]

theorem Diag.check_succ {n : Nat} (d : Diag (n + 1)) :
    d.check sig = ((d.src.check sig) >>= fun _ => walkCheck (ops sig n) 0 d.src d.cospans) := rfl

/-- The identity on a well-formed diagram is well formed. -/
theorem Diag.check_identity {n : Nat} (d : Diag n) :
    (Diag.identity d).check sig = d.check sig := by
  show (d.check sig >>= fun _ => walkCheck (ops sig n) 0 d []) = _
  cases d.check sig <;> rfl

theorem Diag.tgt_identity {n : Nat} (d : Diag n) : (Diag.identity d).tgt sig = .ok d := rfl

/-- Composition along the top boundary preserves well-formedness and computes boundaries. -/
theorem Diag.comp_ok {n : Nat} {d e : Diag (n + 1)} {t : Diag n}
    (hd : d.check sig = .ok ()) (he : e.check sig = .ok ()) (hdt : d.tgt sig = .ok e.src) :
    (Diag.comp d e).check sig = .ok () ∧ (Diag.comp d e).tgt sig = e.tgt sig := by
  have _ := t
  rw [Diag.check_succ] at hd he ⊢
  obtain ⟨_, hs, hd⟩ := bind_ok.mp hd
  obtain ⟨_, hes, he⟩ := bind_ok.mp he
  rw [Diag.tgt_eq_walkEnd] at hdt
  have hw := walkCheck_append (ops sig n) (fwdSound_ops sig n) (b := e.cospans) hd hdt
  refine ⟨?_, ?_⟩
  · show (d.src.check sig >>= fun _ => walkCheck (ops sig n) 0 d.src (d.cospans ++ e.cospans)) = _
    rw [hs]
    show walkCheck (ops sig n) 0 d.src (d.cospans ++ e.cospans) = _
    rw [hw]
    exact walkCheck_index _ he
  · rw [Diag.tgt_eq_walkEnd, Diag.tgt_eq_walkEnd]
    show walkEnd (ops sig n) d.src (d.cospans ++ e.cospans) = _
    rw [walkEnd_append, hdt]
    rfl

end Proofs

namespace Cell

variable {P : CheckedPres}

/-- The identity cell on a well-formed diagram. -/
def identity {n : Nat} (d : IDiag P n) : Cell P (n + 1) d.code d.code where
  code := Diag.identity d.code
  ok := by rw [Diag.check_identity]; exact d.ok
  bdry := by simp [Cell.hasBdry, Diag.tgt_identity]; rfl

/-- Composite of cells along the top boundary. -/
def comp {n : Nat} {a b c : Diag n} (x : Cell P (n + 1) a b) (y : Cell P (n + 1) b c) :
    Cell P (n + 1) a c where
  code := Diag.comp x.code y.code
  ok := by
    have hx := x.bdry
    have hy := y.bdry
    simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hx hy
    rw [isOk_unit_iff] at *
    have := Diag.comp_ok (t := b) ((isOk_unit_iff _).mp x.ok) ((isOk_unit_iff _).mp y.ok)
      (by rw [hx.2, hy.1])
    exact this.1
  bdry := by
    have hx := x.bdry
    have hy := y.bdry
    simp only [Cell.hasBdry, Bool.and_eq_true, decide_eq_true_eq] at hx hy ⊢
    have := Diag.comp_ok (t := b) ((isOk_unit_iff _).mp x.ok) ((isOk_unit_iff _).mp y.ok)
      (by rw [hx.2, hy.1])
    exact ⟨hx.1, this.2.trans hy.2⟩

/-- The atomic double cone of declaration `i`, as a checked diagram. -/
def gen? (P : CheckedPres) (i : Nat) (n : Nat) : Option (IDiag P n) :=
  match P.cones[i]? with
  | some (some d) => match asDim n d with
    | some c => if h : isOk (c.check P.sig) = true then some ⟨c, h⟩ else none
    | none => none
  | _ => none

/-- Attach a one-cospan diagram along an embedding at a boundary, checked. -/
def attach? {n : Nat} {s t : Diag n} (x : Cell P (n + 1) s t) (g : Diag (n + 1)) (b : Boundary)
    (emb : List Nat) : Option (Σ s' t', Cell P (n + 1) s' t') :=
  match attach P.sig x.code g b emb with
  | .ok d =>
    match d.tgt P.sig with
    | .ok t' => (Cell.ofCode? P (n + 1) d.src t' d).map fun c => ⟨_, _, c⟩
    | .error _ => none
  | .error _ => none

end Cell

end Diagram.Internal
