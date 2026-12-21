import Diagram.Internal.Eval
import Diagram.Tactic.Internal

/-!
# The obligations of 3-dimensional declarations whose sides have several events per height

`Ctr` declares a relation `R : α ⊗ α = id`, whose source is one height holding two events, the
two beads `α` on `a a` side by side (what contraction produces). No event list has this code, as
a list of one-event heights, so an obligation stated on event lists would be vacuous. `Model2.eq3`
quantifies over resolutions into heights, so every model must make the height `[α, α]` the
identity (`Model2.eq3_of_sides`), and the sides of every declaration resolve (`sidesResolveB`).
-/

open Diagram.Core Diagram.Internal Diagram.Internal.Eval CategoryTheory Bicategory

namespace K1EvalSidesTest

universe w v u

diagram_signature Bd where
  object x
  arrow a : x -> x
  cell α : a => a

/-- The two beads at one height. -/
def ctr : Diag 2 := Diag.mk (diagram% Bd (a a)) ((heightsCode Bd [[(0, 2), (1, 2)]]).getD [])

/-- The identity on `a a`. -/
def idaa : Diag 2 := Diag.mk (diagram% Bd (a a)) []

/-- The height has two cones in each leg. -/
example : ctr.cospans.map (fun c => ((show List (Cone (Rew 0)) from c.fwd).length,
    (show List (Cone (Rew 0)) from c.bwd).length)) = [(2, 2)] := by decide

/-- `Bd` with the relation `R : ctr = idaa`. -/
def Ctr : CheckedPres where
  pres := ⟨Bd.pres.gens ++ [{ name := "R", kind := .relation, bdry := some ⟨2, ctr, idaa⟩ }]⟩
  sig := Bd.sig
  cones := Bd.cones ++ [none]
  valid := by decide +kernel

theorem hR : bd3 Ctr .relation 3 = some (ctr, idaa) := by decide

theorem shift_len (k : Nat) (r : Rew 1) :
    (show List (Cone (Rew 0)) from Rew.shift 1 [k] r).length =
      (show List (Cone (Rew 0)) from r).length := List.length_map _

/-- Codes of event lists have one forward cone per cospan. -/
theorem one_cone (hA : AtomBdry Ctr) : ∀ (es : List Event) (cs : List (Cospan (Rew 1))),
    seqCode Ctr es = some cs → ∀ c ∈ cs, (show List (Cone (Rew 0)) from c.fwd).length = 1
  | [], cs, h, c, hc => by
    simp only [seqCode, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact absurd hc List.not_mem_nil
  | e :: es, cs, h, c, hc => by
    simp only [seqCode, List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    rcases he : evCode Ctr e with _ | c₁
    · rw [he] at h; cases h
    rw [he, Option.bind_some] at h
    rcases hs : List.mapM (evCode Ctr) es with _ | cs'
    · rw [hs] at h; cases h
    rw [hs, Option.bind_some, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [evCode] at he
      rcases ha : atom2 Ctr e.2 with _ | c₀
      · rw [ha] at he; cases he
      rw [ha, Option.map_some, Option.some.injEq] at he
      subst he
      obtain ⟨s, t, k, kb, -, hk, -⟩ := hA e.2 c₀ ha
      show (show List (Cone (Rew 0)) from Rew.shift 1 [e.1] c₀.fwd).length = 1
      rw [shift_len, hk]; rfl
    · exact one_cone hA es cs' hs c hc

/-- **No event list codes the source of `R`**: an obligation on event lists would be vacuous. -/
theorem no_events (es : List Event) : seqCode Ctr es ≠ some ctr.cospans := by
  intro h
  have h1 := one_cone (atomBdry_of_atomBdryB Ctr (by decide +kernel)) es _ h
  have h2 : ∃ c ∈ ctr.cospans, (show List (Cone (Rew 0)) from c.fwd).length = 2 :=
    ⟨_, List.mem_singleton_self _, by decide⟩
  obtain ⟨c, hc, hl⟩ := h2
  have := h1 c hc
  omega

/-- The sides of every declaration of `Ctr` resolve into heights. -/
theorem ctr_sides : SidesResolve Ctr := sidesResolve_of_sidesResolveB (by decide +kernel)

theorem hseq : seqOK Ctr 0 0 (diagram% Bd (a a)).cospans (flat [[(0, 2), (1, 2)]]) := by decide

/-- **The obligation of `R` is not vacuous**: in every model in a strict 2-category, the height
of the two beads, `α` applied on the right letter and then on the left, is the identity. -/
theorem R_holds {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : Model2 Ctr B) :
    M.toGens2.evalSeq 0 0 _ [(1, 2), (0, 2)] hseq ≫ eqToHom (M.toGens1.evalW_congr rfl _ _) =
      M.toGens2.evalSeq 0 0 (diagram% Bd (a a)).cospans [] (by decide) :=
  M.eq3 .relation 3 ctr idaa hR 0 0 [[(0, 2), (1, 2)]] [] hseq (by decide) (by decide)
    (by decide) (by decide) rfl

/-- `Ctr` has no 3-generators and no 4-dimensional declarations. -/
example : bd3ReadB Ctr = true := by decide +kernel
example : sidesResolve4B Ctr = true := by decide +kernel

end K1EvalSidesTest
