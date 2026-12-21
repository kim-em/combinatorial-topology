module

public import Diagram.Internal.Eval.Schedule
public import Diagram.Internal.Eval.Unit4

/-!
# Diagram.Internal.Eval.HeightSep — the heights of a checked code are separated

`steps_sched` (order independence) assumes `Sep`: the source blocks of a height are disjoint and
run left to right. For the heights of a checked code this holds, under `AtomBdry`. The forward
cones of a checked cospan are sorted with disjoint sources (`spliceFwd_sorted`), and each source
is its generator's declared source (`sortedE_of`). So every height of a resolution is separated
(`ResolutionH.sep`), and any typed order of its events has the value of `flat`
(`ResolutionH.steps_sched`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe w v u

variable {P : CheckedPres}

/-- Sorted events are separated. -/
theorem sep_of_sortedE : ∀ {pos : Nat} {es : List Event}, SortedE P pos es → Sep P es
  | _, [], _ => fun m hm => absurd hm (by simp)
  | _, [_], _ => fun m hm => absurd hm (by simp)
  | _, e :: e' :: es, ⟨_, h₁, h₂⟩ => by
    intro m hm
    rcases m with _ | m
    · exact h₁
    · have := sep_of_sortedE (es := e' :: es) ⟨h₁, h₂⟩ m (by simp at hm ⊢; omega)
      exact this

/-- **The heights of a checked code are separated.** -/
theorem sep_of_walkCheck (hA : AtomBdry P) : ∀ (cs : List (Cospan (Rew 1))) (i : Nat)
    (src : DiagN Cell0 Rew0) (hs : List (List Event)),
    walkCheck (ops P.sig 1) i src cs = .ok () → heightsCode P hs = some cs → ∀ es ∈ hs, Sep P es
  | cs, _, _, [], _, _ => fun _ h => absurd h (by simp)
  | cs, i, ⟨src, w⟩, es :: hs, h, hc => by
    obtain ⟨c, cs', hc1, hc2, rfl⟩ := heightsCode_cons hc
    obtain ⟨⟨F, B⟩, hFB, rfl⟩ := Option.map_eq_some_iff.mp hc1
    simp only [walkCheck] at h
    obtain ⟨s, hw1, h1⟩ := bind_ok.mp h
    obtain ⟨r', -, h2⟩ := bind_ok.mp h1
    obtain ⟨u1, -, h3⟩ := bind_ok.mp h2
    obtain ⟨s', -, h4⟩ := bind_ok.mp h3
    cases u1
    rw [withCtx_ok] at hw1
    split at h4
    · simp [raise, bind, Except.bind] at h4
    obtain ⟨outF, hoF⟩ := checkR_splice (o := ops P.sig 0) hw1
    have hS : SortedE P 0 es := sortedE_of hA hFB (spliceFwd_sorted _ _ _ _ _ hoF)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sep_of_sortedE hS
    · exact sep_of_walkCheck hA cs' (i + 1) r' hs h4 hc2 x hx

/-- Every height of a resolution is separated. -/
theorem ResolutionH.sep (hA : AtomBdry P) {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c) :
    ∀ es ∈ r.hs, Sep P es := by
  have hd : c.code.check P.sig = .ok () := (isOk_unit_iff _).mp c.ok
  change ((ops P.sig 1).checkD c.code.src >>= fun _ =>
    walkCheck (ops P.sig 1) 0 c.code.src c.code.cospans) = Except.ok () at hd
  obtain ⟨u1, -, hwalk⟩ := bind_ok.mp hd
  exact sep_of_walkCheck hA _ 0 _ r.hs hwalk r.code

/-- **Order independence for checked codes.** Any typed schedule of all the events of a height of
a resolution, each at its offset in the current word, has the value of the height applied right
to left, as `flat` applies it. -/
theorem ResolutionH.steps_sched {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    (G : Gens2 P B) (hA : AtomBdry P) {s t : Diag 1} {c : Cell P 2 s t} (r : ResolutionH c)
    {es : List Event} (he : es ∈ r.hs) {a b : Nat} {w : Word} {σ : List Nat}
    (hσ : σ.Perm (List.range es.length)) :
    Steps G a b w (sched P (evOf es) (gapOf P es) (baseOf es) (fun _ => false) σ) es.reverse :=
  Eval.steps_sched G (r.sep hA es he) hσ

end Diagram.Internal.Eval
