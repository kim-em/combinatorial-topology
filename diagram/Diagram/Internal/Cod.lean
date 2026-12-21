module

public import Diagram.Internal.Dense
public import Diagram.Internal.Lens

/-!
# Diagram.Internal.Cod — codomains of checked rewrites are valid

`CodOK (ops sig n)` for every `n`: if `d` is a well-formed code and `checkR r d = .ok d'`,
then `d'` is well formed.  With it, `check_iff_zigzag` is the unconditional one-level
statement: a code checks iff its source checks and its slices form a valid dense zigzag
(`Zigzag.OK`) over the operational level.  Since attaching, composing and lens replacement
all produce codes that are then checked or proved valid, this covers every operation.

The induction needs one more property of each level, `BwdComplete`: backward application
recovers the domain of a checked rewrite (`spliceBwd` undoes `spliceFwd`).
-/

@[expose] public section

namespace Diagram.Internal

open Diagram.Core Diagram.Theory.Shape

variable {D R : Type}

/-- Backward application recovers the domain of a checked rewrite. -/
def BwdComplete (o : LevelOps D R) : Prop :=
  ∀ r a b, o.checkR r a = .ok b → o.bwd r b = .ok a

/-! ## Level zero -/

theorem bwdComplete_ops0 (sig : Signature) : BwdComplete (ops0 sig) := by
  intro r a b h
  cases r with
  | id => simp [ops0] at h; subst h; rfl
  | step x y l =>
    simp only [ops0] at h
    by_cases hx : x ≠ a
    · simp [hx, raise, bind, Except.bind] at h
    · simp only [ne_eq, Decidable.not_not] at hx
      subst hx
      rcases h1 : findGen sig x.gen with e | _ <;> simp [h1, bind, Except.bind] at h
      rcases h2 : findGen sig y.gen with e | _ <;> simp [h2] at h
      by_cases h3 : x.gen.dim < y.gen.dim <;> simp [h3, raise, pure, Except.pure] at h
      rcases h4 : checkLabel sig x.gen y.gen l with e | _ <;> simp [h4] at h
      subst h
      simp [ops0]

theorem codOK_ops0 (sig : Signature) : CodOK (ops0 sig) := by
  intro r a b ha h
  cases r with
  | id => simp [ops0] at h; subst h; exact ha
  | step x y l =>
    simp only [ops0] at h
    by_cases hx : x ≠ a
    · simp [hx, raise, bind, Except.bind] at h
    · simp only [ne_eq, Decidable.not_not] at hx
      subst hx
      rcases h1 : findGen sig x.gen with e | _ <;> simp [h1, bind, Except.bind] at h
      rcases h2 : findGen sig y.gen with e | e2 <;> simp [h2] at h
      by_cases h3 : x.gen.dim < y.gen.dim <;> simp [h3, raise, pure, Except.pure] at h
      rcases h4 : checkLabel sig x.gen y.gen l with e | _ <;> simp [h4] at h
      subst h
      simp [ops0, h2, bind, Except.bind, pure, Except.pure]

/-! ## Splicing -/

section Splice

variable (o : LevelOps D R)

theorem spliceBwd_spliceFwd {pos : Nat} {cones : List (Cone R)} {cs cs' : List (Cospan R)}
    (h : spliceFwd o pos cones cs = .ok cs') : spliceBwd o pos cones cs' = .ok cs := by
  induction cones generalizing pos cs cs' with
  | nil => simp [spliceFwd] at h; subst h; rfl
  | cons c cones ih =>
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ite_false] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ite_false] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ite_false] at h
    have e3 := not_not.mp h3
    obtain ⟨tail, htail, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hA : (cs.take (c.index - pos)).length = c.index - pos := by simp; omega
    simp only [spliceBwd, h1, ite_false]
    rw [List.drop_left' hA]
    have hlen : ¬ ((cs.take (c.index - pos) ++ c.body.target :: tail).length < c.index - pos + 1 ∨
        c.body.target ≠ c.body.target) := by simp; omega
    simp only [hlen, ite_false, ih htail, bind, Except.bind, pure, Except.pure,
      List.take_left' hA, Except.ok.injEq]
    have hl' : ((cs.drop (c.index - pos)).take c.body.source.length).length =
        c.body.source.length := by simp; omega
    rw [List.append_assoc, ← e3, hl', List.take_append_drop, List.take_append_drop]

end Splice

theorem bwdComplete_succOps (o : LevelOps D R) : BwdComplete (succOps o) := by
  intro cones d d' h
  simp only [succOps] at h
  obtain ⟨sl, -, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, -, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp [succOps, spliceBwd_spliceFwd o hcs, bind, Except.bind, pure, Except.pure]

/-! ## Walking a spliced cospan list -/

section Walk

variable {o : LevelOps D R}

theorem nth?_getD [Inhabited D] {l : List D} {k : Nat} {x : D} (h : nth? l k = some x) :
    l.getD k default = x := by
  induction l generalizing k with
  | nil => simp [nth?] at h
  | cons a l ih =>
    cases k with
    | zero => simp [nth?] at h; subst h; rfl
    | succ k => simp only [nth?] at h; simpa using ih h

theorem nthE_getD [Inhabited D] {l : List D} {k i : Nat} {x : D} (h : nthE i l k = .ok x) :
    l.getD k default = x := by
  simp only [nthE] at h
  split at h
  · rename_i a ha; simp at h; subst h; exact nth?_getD ha
  · simp [raise] at h

/-- Walk ends of prefixes are the regular slices. -/
theorem walkEnd_take [Inhabited D] {r : D} {cs : List (Cospan R)} {sl : List D}
    (h : slicesAux o r cs = .ok sl) :
    ∀ j, j ≤ cs.length → walkEnd o r (cs.take j) = .ok (sl.getD (2 * j) default) := by
  induction cs generalizing r sl with
  | nil =>
    intro j hj
    simp at hj; subst hj
    simp [slicesAux] at h; subst h; rfl
  | cons c cs ih =>
    intro j hj
    simp only [slicesAux] at h
    obtain ⟨s, hs, h⟩ := bind_ok.mp h
    obtain ⟨r', hr', h⟩ := bind_ok.mp h
    obtain ⟨sl', hsl', h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases j with
    | zero => rfl
    | succ j =>
      have := ih hsl' j (by simp at hj; omega)
      simp only [List.take_succ_cons, walkEnd, hs, hr', bind, Except.bind]
      rw [this]; rfl

/-- The end of a successful walk from a valid slice is valid. -/
theorem checkD_walkEnd (hf : FwdSound o) {i : Nat} {r e : D} {cs : List (Cospan R)}
    (hr : o.checkD r = .ok ()) (hw : walkCheck o i r cs = .ok ()) (he : walkEnd o r cs = .ok e) :
    o.checkD e = .ok () := by
  induction cs generalizing i r with
  | nil => simp [walkEnd] at he; subst he; exact hr
  | cons c cs ih =>
    simp only [walkCheck] at hw
    obtain ⟨s, hs, h1⟩ := bind_ok.mp hw
    obtain ⟨r', hr', h2⟩ := bind_ok.mp h1
    obtain ⟨u, hu, h3⟩ := bind_ok.mp h2
    obtain ⟨s', -, h4⟩ := bind_ok.mp h3
    rw [withCtx_ok] at hs hr' hu
    by_cases hne : s' ≠ s
    · simp [hne, raise, bind, Except.bind] at h4
    · simp only [hne, ite_false] at h4
      simp only [walkEnd, hf _ _ _ hs, hr', bind, Except.bind] at he
      exact ih (by cases u; exact hu) h4 he

theorem checkCones_mem {sl : List D} {i : Nat} {cones : List (Cone R)}
    (h : checkCones o sl i cones = .ok ()) : ∀ c ∈ cones, checkCone o sl c = .ok () := by
  induction cones generalizing i with
  | nil => simp
  | cons c cones ih =>
    simp only [checkCones] at h
    obtain ⟨u, hu, h⟩ := bind_ok.mp h
    rw [withCtx_ok] at hu
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · cases u; exact hu
    · exact ih h c' hc'

/-- What a checked cone guarantees about its target cospan. -/
theorem checkCone_target {sl : List D} {c : Cone R} (h : checkCone o sl c = .ok ()) :
    ∃ r₀ rₘ ts, nthE (o.dim + 1) sl (2 * c.index) = .ok r₀ ∧
      nthE (o.dim + 1) sl (2 * (c.index + c.body.source.length)) = .ok rₘ ∧
      o.checkR c.body.target.fwd r₀ = .ok ts ∧ o.checkR c.body.target.bwd rₘ = .ok ts := by
  simp only [checkCone] at h
  split at h
  · simp [raise, bind, Except.bind] at h
  split at h
  · simp [raise, bind, Except.bind] at h
  obtain ⟨r₀, h0, h⟩ := bind_ok.mp h
  obtain ⟨rₘ, hm, h⟩ := bind_ok.mp h
  obtain ⟨ts, hts, h⟩ := bind_ok.mp h
  obtain ⟨ts', hts', h⟩ := bind_ok.mp h
  by_cases hne : ts ≠ ts'
  · simp [hne, raise, bind, Except.bind] at h
  · have e := not_not.mp hne
    exact ⟨r₀, rₘ, ts, h0, hm, hts, by rw [e]; exact hts'⟩

/-- **Walking a spliced list.**  If the cospans `cs` (positions `pos …` of a diagram with
slices `sl`) walk successfully from a valid `r`, every cone checks against `sl`, and the walk
ends of the prefixes of `cs` are the slices, then the spliced list walks successfully. -/
theorem walkCheck_spliceFwd [Inhabited D] (hf : FwdSound o) (hb : BwdComplete o) (sl : List D) :
    ∀ (cones : List (Cone R)) (pos i : Nat) (r : D) (cs cs' : List (Cospan R)),
      spliceFwd o pos cones cs = .ok cs' → (∀ c ∈ cones, checkCone o sl c = .ok ()) →
      o.checkD r = .ok () → walkCheck o i r cs = .ok () →
      (∀ j, j ≤ cs.length → walkEnd o r (cs.take j) = .ok (sl.getD (2 * (pos + j)) default)) →
      walkCheck o i r cs' = .ok () := by
  intro cones
  induction cones with
  | nil => intro pos i r cs cs' h _ _ hw _; simp [spliceFwd] at h; subst h; exact hw
  | cons c cones ih =>
    intro pos i r cs cs' h hcones hr hw hE
    simp only [spliceFwd] at h
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ite_false] at h
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ite_false] at h
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ite_false] at h
    obtain ⟨tail, htail, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    -- names for the pieces
    set g := c.index - pos with hg
    set l := c.body.source.length with hl
    set A := cs.take g
    set B := (cs.drop g).take l
    set C := (cs.drop g).drop l
    have hcs : cs = A ++ (B ++ C) := by
      simp only [A, B, C]; rw [List.take_append_drop, List.take_append_drop]
    have hAlen : A.length = g := by simp [A]; omega
    have hBlen : B.length = l := by simp [B]; omega
    -- the old walk, split
    rw [hcs] at hw
    obtain ⟨hwA, r₁, hr₁, hwBC⟩ := walkCheck_split o hf hw
    obtain ⟨hwB, r₂, hr₂, hwC⟩ := walkCheck_split o hf hwBC
    -- the cone's slices are the walk ends
    obtain ⟨r₀, rₘ, ts, h0, hm, hts, hts'⟩ := checkCone_target (hcones c (by simp))
    have e₁ : r₁ = r₀ := by
      have := hE g (by omega)
      rw [show cs.take g = A from rfl, hr₁, show pos + g = c.index by omega] at this
      cases this; exact nthE_getD h0
    have hAB : walkEnd o r (A ++ B) = .ok r₂ := by
      rw [walkEnd_append, hr₁]; simpa [bind, Except.bind] using hr₂
    have e₂ : r₂ = rₘ := by
      have := hE (g + l) (by omega)
      have ht : cs.take (g + l) = A ++ B := by simp [A, B, List.take_add]
      rw [ht, hAB, show pos + (g + l) = c.index + l by omega] at this
      cases this; exact nthE_getD hm
    subst e₁ e₂
    have hwAB : walkCheck o i r (A ++ B) = .ok () := by
      have hw' := hw
      rw [← List.append_assoc] at hw'
      exact (walkCheck_split o hf hw').1
    have hr₂ok : o.checkD r₂ = .ok () := checkD_walkEnd hf hr hwAB hAB
    -- the new walk
    rw [walkCheck_append o hf hwA hr₁]
    simp only [walkCheck, withCtx, hts, hb _ _ _ hts', hr₂ok, hts', bind, Except.bind, ne_eq,
      not_true_eq_false, ite_false]
    refine ih (c.index + l) _ r₂ C tail htail (fun c' hc' => hcones c' (by simp [hc'])) hr₂ok
      (walkCheck_index o hwC) ?_
    intro j hj
    have := hE (g + l + j) (by simp [C] at hj; omega)
    have ht : cs.take (g + l + j) = A ++ B ++ C.take j := by
      simp only [A, B, C, List.take_add, List.drop_drop, List.append_assoc]
    rw [ht, walkEnd_append, hAB] at this
    simpa [bind, Except.bind, show pos + (g + l + j) = c.index + l + j by omega] using this

end Walk

/-- **Codomains of checked rewrites are valid**, one level up. -/
theorem codOK_succOps [Inhabited D] {o : LevelOps D R} (hf : FwdSound o) (hb : BwdComplete o) :
    CodOK (succOps o) := by
  intro cones d d' hd h
  simp only [succOps] at h hd ⊢
  obtain ⟨sl, hsl, h⟩ := bind_ok.mp h
  obtain ⟨cs, hcs, h⟩ := bind_ok.mp h
  obtain ⟨_, hcc, h⟩ := bind_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨u, hu, hw⟩ := bind_ok.mp hd
  cases u
  simp only [hu, bind, Except.bind]
  exact walkCheck_spliceFwd hf hb sl cones 0 0 d.source d.cospans cs hcs
    (checkCones_mem hcc) hu hw (fun j hj => by simpa using walkEnd_take hsl j hj)

instance instInhabitedDiag : (n : Nat) → Inhabited (Diag n)
  | 0 => ⟨(default : Cell0)⟩
  | n + 1 => ⟨Diag.identity (instInhabitedDiag n).default⟩

theorem bwd_cod_ops (sig : Signature) : (n : Nat) → BwdComplete (ops sig n) ∧ CodOK (ops sig n)
  | 0 => ⟨bwdComplete_ops0 sig, codOK_ops0 sig⟩
  | n + 1 =>
    letI := instInhabitedDiag n
    ⟨bwdComplete_succOps (ops sig n),
      codOK_succOps (fwdSound_ops sig n) (bwd_cod_ops sig n).1⟩

/-- `CodOK` at every level of `ops sig`. -/
theorem codOK_ops (sig : Signature) (n : Nat) : CodOK (ops sig n) := (bwd_cod_ops sig n).2

/-- **The diagram checker matches dense zigzag validity, one level, unconditionally.** -/
theorem check_iff_zigzag (sig : Signature) (n : Nat) (d : Diag (n + 1)) :
    letI := instInhabitedDiag n
    Diag.check sig d = .ok () ↔
      Diag.check sig (Diag.src d) = .ok () ∧
        ∃ sl, Diag.slices sig d = .ok sl ∧ (denseZigzag (ops sig n) sl (Diag.cospans d)).OK := by
  let _ := instInhabitedDiag n
  rw [check_iff_dense]
  constructor
  · rintro ⟨hs, sl, hsl, hok⟩
    exact ⟨hs, sl, hsl, zigzag_ok_of_sliceOK (codOK_ops sig n) hok⟩
  · rintro ⟨hs, sl, hsl, hok⟩
    exact ⟨hs, sl, hsl, sliceOK_of_zigzag_ok hok⟩

end Diagram.Internal
