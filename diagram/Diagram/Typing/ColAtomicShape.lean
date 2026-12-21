module

public import Diagram.Typing.ColAtomicProof
public import Diagram.Typing.ConeAtomic3

/-!
# Diagram.Typing.ColAtomicShape — the degeneracy of `ColAtomic` one level down

For a checked 3-diagram without weak units in its slices (`UF3`), the restricted neighbourhood
`N` of a point `[sⱼ, sₜ, sᵥ]` has unit-free 1-slices in each of its 2-slices
(`nbRes_slices1UF`). Its 2-slices are pullbacks of the legs of `d`'s cospan `j`, and their
1-slices are windows of 1-slices of `d`'s 2-slices (`restrict_slUF`, `pb_slUF`).

So the components of `ColAtomic`'s degeneracy are `TopDeg`s (`colAtomic_shape_uf3`). They insert
weak-unit cospans and are identities elsewhere. `topDeg_square` reads a naturality square of
legs `α ≫ f = f' ≫ β` between two `TopDeg`s off at the hit heights.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal

variable {sig : Signature}

/-- The slices of a 2-diagram are unit-free. -/
def SlUF (X : (LL sig 2).Obj) : Prop :=
  (∀ i, UF (labLevel sig) 1 (Zigzag.reg (L := LL sig 1) X i)) ∧
    ∀ j, UF (labLevel sig) 1 (Zigzag.sing (L := LL sig 1) X j)

/-- Restricting a 2-diagram to a window keeps its slices unit-free. -/
theorem restrict_slUF {X Y : Zigzag (LL sig 1)} {lo hi : Nat} {ss : List Emb}
    (h : restrictZ (NbOps.iter (labLevel sig) 1) X (.win lo hi ss) = some Y) (hX : SlUF X) :
    SlUF Y := by
  obtain ⟨-, -, -, -, hR, hS⟩ := restrictZ_one h
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨hx, a, b, s, -, hh, hw⟩ := hR i.val i.isLt
    exact hw ▸ uf1_win (hX.1 _) hh
  · obtain ⟨hx, a, b, s, -, ⟨hh, hw⟩, -⟩ := hS j.val j.isLt
    exact hw ▸ uf1_win (hX.2 _) hh

/-- Pulling a map of 2-diagrams back along a window keeps the slices of both ends unit-free. -/
theorem pb_slUF {F : ZMap (LL sig 1)} {lo hi : Nat} {ss : List Emb} {E' : Emb}
    {g : ZMap (LL sig 1)}
    (h : pullbackZ (NbOps.iter (labLevel sig) 1) F (.win lo hi ss) = some (E', g))
    (hd : SlUF F.dom) (hc : SlUF F.cod) : SlUF g.dom ∧ SlUF g.cod := by
  obtain ⟨hlo, hhi, D, hE', hX, hY, -⟩ := pullbackZ_inv _ h
  rw [hE'] at hX
  exact ⟨restrict_slUF hX hd, restrict_slUF hY hc⟩

variable {P : CheckedPres}

/-- The 2-slices of a checked 3-diagram without weak units in its slices have unit-free
slices. -/
theorem dec3_slUF {d : Diag 3} (hd : d.check P.sig = .ok ()) (hU : UF3 P d)
    {D : (LL P.sig 3).Obj} (hD : decD P.sig 3 d = some D) :
    (∀ i, SlUF (Zigzag.reg (L := LL P.sig 2) D i)) ∧
      ∀ j, SlUF (Zigzag.sing (L := LL P.sig 2) D j) := by
  let _ := instInhabitedDiag 2
  obtain ⟨sl, hsl, hk, hreg, hsing, -, -⟩ := decZ_some (o := ops P.sig 2) (L := LL P.sig 2)
    (dO := (dec P.sig 2).1) (dM := (dec P.sig 2).2)
    (d := (show DiagN (Diag 2) (Rew 2) from d)) hD
  obtain ⟨sl', hsl', hok⟩ := checkD_slices (o := ops P.sig 2) (fwdSound_ops P.sig 2) hd
  rw [hsl] at hsl'
  obtain rfl := Except.ok.inj hsl'
  have hlen := (slicesAux_spec hsl).1
  have hU' := hU sl hsl
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hi : i.val ≤ (show DiagN (Diag 2) (Rew 2) from d).cospans.length := by
      have := i.isLt; omega
    exact uf_slices (hok.reg_ok i.val hi) (hreg i) (hU' _ (getD_mem (by omega))).2
  · have hj : j.val < (show DiagN (Diag 2) (Rew 2) from d).cospans.length := by
      have := j.isLt; omega
    exact uf_slices (codOK_ops P.sig 2 _ _ _ (hok.reg_ok j.val (Nat.le_of_lt hj)) (hok.fwd_ok _ hj))
      (hsing j) (hU' _ (getD_mem (by omega))).2

/-- **The neighbourhood of a point `[sⱼ, sₜ, sᵥ]` has unit-free 1-slices** in a checked
3-diagram without weak units in its slices. -/
theorem nbRes_slices1UF (hL : LabelLawful P.sig) {d : Diag 3} (hd : d.check P.sig = .ok ())
    (hU : UF3 P d) {D : (LL P.sig 3).Obj} (hD : decD P.sig 3 d = some D) {j t v : Nat}
    {N : (LL P.sig 3).Obj}
    (hN : nbRes P 3 D [.singular j, .singular t, .singular v] = some N) : Slices1UF N := by
  obtain ⟨X, hX, hDok⟩ := decD_sound hL 3 hd
  rw [hD] at hX
  obtain rfl := Option.some.inj hX
  obtain ⟨uR, uS⟩ := dec3_slUF hd hU hD
  obtain ⟨hj, E, eA, eB, pA, pB, hE, hpA, hpB, -, rfl⟩ := nbRes_sing_legs (n := 1) hDok hN
  obtain ⟨-, -, eA', eB', -, -, -, -, rfl⟩ := nbhd2_sing hE
  have fA : SlUF (D.fwd ⟨j, hj⟩).dom := by
    show SlUF ((LL P.sig 2).src (D.fwd ⟨j, hj⟩)); rw [hDok.fwd_src]; exact uR _
  have fC : SlUF (D.fwd ⟨j, hj⟩).cod := by
    show SlUF ((LL P.sig 2).tgt (D.fwd ⟨j, hj⟩)); rw [hDok.fwd_tgt]; exact uS _
  have bA : SlUF (D.bwd ⟨j, hj⟩).dom := by
    show SlUF ((LL P.sig 2).src (D.bwd ⟨j, hj⟩)); rw [hDok.bwd_src]; exact uR _
  have bC : SlUF (D.bwd ⟨j, hj⟩).cod := by
    show SlUF ((LL P.sig 2).tgt (D.bwd ⟨j, hj⟩)); rw [hDok.bwd_tgt]; exact uS _
  obtain ⟨a1, a2⟩ := pb_slUF hpA fA fC
  obtain ⟨b1, -⟩ := pb_slUF hpB bA bC
  rintro Y (⟨i, rfl⟩ | ⟨k, rfl⟩)
  · by_cases hi : i.val = 0
    · have e : (legsN pA pB).reg i = pA.dom := by simp [legsN, hi]; rfl
      exact e ▸ a1
    · have e : (legsN pA pB).reg i = pB.dom := by simp [legsN, hi]; rfl
      exact e ▸ b1
  · exact a2

/-- **Per-column atomicity with the shape of the degeneracy, under `UF3`.** The components of
the degeneracy `δ : nf N → N` are `TopDeg`s. -/
theorem colAtomic_shape_uf3 (hL : LabelLawful P.sig) (hC : ConesNormal P) (hCU : ConesUF P)
    {d : Diag 3} (hd : d.check P.sig = .ok ()) (ht : LocalTyped P 3 d) (hU : UF3 P d)
    {D : (LL P.sig 3).Obj} (hD : decD P.sig 3 d = some D) {j t v : Nat}
    (hp : (PtOps.iter (labLevel P.sig) 3).le D [.singular j, .singular t, .singular v]
      [.singular j, .singular t, .singular v]) :
    ∃ (N : (LL P.sig 3).Obj) (δ : (LL P.sig 3).Mor),
      nbRes P 3 D [.singular j, .singular t, .singular v] = some N ∧
      ((labOps P.sig).iter 3).Deg δ ∧ (LL P.sig 3).tgt δ = N ∧
      (LL P.sig 3).src δ = nf P.sig 3 N ∧
      UF (labLevel P.sig) 3 ((LL P.sig 3).src δ) ∧
      ((∃ c a, labD P.sig 3 D [.singular j, .singular t, .singular v] = some c ∧
          coneOf P c.gen = some ⟨3, a⟩ ∧ decD P.sig 3 a = some ((LL P.sig 3).src δ)) ∨
        ∃ A : (LL P.sig 2).Obj, (LL P.sig 3).src δ = (Zigzag.identity A : (LL P.sig 3).Obj)) ∧
      (∀ i, TopDeg (ZMap.regC (L := LL P.sig 2) δ i)) ∧
        ∀ j, TopDeg (ZMap.singC (L := LL P.sig 2) δ j) := by
  obtain ⟨N, δ, hN, h1, h2, h3, h4, h5, h6⟩ := colAtomic_shape hL hC hCU hd ht hD hp
  exact ⟨N, δ, hN, h1, h2, h3, h4, h5, h6 (nbRes_slices1UF hL hd hU hD hN)⟩

/-! ## Squares of legs between top-level degeneracies -/

section Square

variable {L : Level}

/-- The value of the singular map at a natural-number height. -/
def singAt (g : ZMap L) (n : Nat) : Option Nat :=
  if h : n < g.dom.len then some (g.sing ⟨n, h⟩).val else none

/-- The singular component at a natural-number height. -/
def singCAt (g : ZMap L) (n : Nat) : Option L.Mor :=
  if h : n < g.dom.len then some (g.singC ⟨n, h⟩) else none

theorem singAt_comp {f g : ZMap L} (h : f.cod.len = g.dom.len) (n : Nat) (hn : n < f.dom.len) :
    singAt (ZMap.comp f g) n = some (g.sing (Fin.cast h (f.sing ⟨n, hn⟩))).val := by
  unfold ZMap.comp
  split
  · simp [singAt, hn]
  · contradiction

theorem singCAt_comp {f g : ZMap L} (h : f.cod.len = g.dom.len) (n : Nat) (hn : n < f.dom.len) :
    singCAt (ZMap.comp f g) n =
      some (L.comp (f.singC ⟨n, hn⟩) (g.singC (Fin.cast h (f.sing ⟨n, hn⟩)))) := by
  unfold ZMap.comp
  split
  · simp [singCAt, hn]
  · contradiction

theorem sing_castZ {X Y : Zigzag L} (e : X = Y) (x : Fin X.len) (h : X.len = Y.len) :
    X.sing x = Y.sing (Fin.cast h x) := by
  subst e; rfl

/-- **A square of legs between top-level degeneracies, at the hit heights.** If
`α ≫ f = f' ≫ β` with `α`, `β` top-level degeneracies, then at every height `i` of the source
of `α`, `f` sends `α.sing i` to `β.sing (f'.sing i)` with the same singular component as `f'`
at `i`. -/
theorem topDeg_square (hL : Lawful L) {α β f f' : ZMap L} (hα : TopDeg α) (hβ : TopDeg β)
    (hf : f.OK) (hf' : f'.OK) (e1 : α.cod = f.dom) (e2 : f'.cod = β.dom)
    (hsq : ZMap.comp α f = ZMap.comp f' β) (i : Fin α.dom.len) (i' : Fin f'.dom.len)
    (hi : i'.val = i.val) :
    (f.sing (Fin.cast (congrArg Zigzag.len e1) (α.sing i))).val =
        (β.sing (Fin.cast (congrArg Zigzag.len e2) (f'.sing i'))).val ∧
      f.singC (Fin.cast (congrArg Zigzag.len e1) (α.sing i)) = f'.singC i' := by
  have h1 := congrArg Zigzag.len e1
  have h2 := congrArg Zigzag.len e2
  have hi2 : i.val < f'.dom.len := hi ▸ i'.isLt
  have ei : (⟨i.val, hi2⟩ : Fin f'.dom.len) = i' := Fin.ext hi.symm
  have s1 := congrArg (fun g => singAt g i.val) hsq
  have s2 := congrArg (fun g => singCAt g i.val) hsq
  rw [singAt_comp h1 _ i.isLt, singAt_comp h2 _ hi2, ei] at s1
  rw [singCAt_comp h1 _ i.isLt, singCAt_comp h2 _ hi2, ei] at s2
  simp only [Option.some.injEq] at s1 s2
  refine ⟨s1, ?_⟩
  -- the identity components cancel
  rw [hα.singC i, hβ.singC] at s2
  have ea : α.dom.sing i = f.dom.sing (Fin.cast h1 (α.sing i)) := by
    rw [← hα.sing_eq hL i]; exact sing_castZ e1 _ h1
  have eb : β.dom.sing (Fin.cast h2 (f'.sing i')) = f'.cod.sing (f'.sing i') :=
    (sing_castZ e2 _ h2).symm
  rw [ea, ← hf.singC_src, eb, ← hf'.singC_tgt, hL.id_comp _ (hf.singC_ok _),
    hL.comp_id _ (hf'.singC_ok _)] at s2
  exact s2

end Square

end Diagram.Typing
