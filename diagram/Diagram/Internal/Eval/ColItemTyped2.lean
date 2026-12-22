module

public import Diagram.Internal.Eval.ColItemTyped1

/-!
# Diagram.Internal.Eval.ColItemTyped2 — the leg of an atomic 3-cone is one full cone (K2)

A checked leg `[⟨0, kc⟩]` of a 2-diagram `X` whose decoded rewrite has at most one target height
is a single cone consuming every cospan of `X`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Theory.Normalize.Relative Diagram.Internal
  Diagram.Internal.Eval

variable {P : CheckedPres}

theorem full_cone {X m : DiagN (Diag 1) (Rew 1)} {kc : ConeBody (Rew 1)}
    (hR : (ops P.sig 2).checkR [⟨0, kc⟩] X = .ok m) {la : ZMap (LL P.sig 1)}
    (hd : decR P.sig 2 X [⟨0, kc⟩] = some la) (h1 : la.cod.len ≤ 1) :
    ∃ sX, slicesAux (ops P.sig 1) X.source X.cospans = .ok sX ∧ kc.source = X.cospans ∧
      checkCone (ops P.sig 1) sX ⟨0, kc⟩ = .ok () ∧ m.cospans = [kc.target] ∧
      decD P.sig 2 X = some la.dom ∧ decD P.sig 2 m = some la.cod ∧ la.cod.len = 1 ∧
      la.dom.len = X.cospans.length ∧
      (∀ j (hj : j < la.dom.len), decR P.sig 1 (sX.getD (2 * j + 1) (instInhabitedDiag 1).default)
        (kc.sing.getD j (Rew.id 1)) = some (la.singC ⟨j, hj⟩)) ∧
      (∀ i, la.regC i = (LL P.sig 1).id (la.dom.reg (la.reg i))) ∧
      (∀ t (ht : t < la.cod.len + 1), (la.reg ⟨t, ht⟩).val = t * X.cospans.length) := by
  obtain ⟨sl, fs, hsl, hfs, hseg, -, hdX, hdm, hfl, hfw, hreg, -, hsing, hrc⟩ :=
    decRS_facts (n := 1) hR hd
  have hfs' := hfs
  simp only [segsOf, Nat.zero_le, true_and, Nat.zero_add] at hfs'
  split at hfs'
  · rename_i hle
    simp only [Option.map_some, List.replicate_zero, List.nil_append, Option.some.injEq] at hfs'
    subst hfs'
    have hL1 : X.cospans.length - kc.source.length = 0 := by
      simp at hfl; omega
    have hsrc : kc.source.length = X.cospans.length := by omega
    rw [hL1] at hfl hfw hreg hsing hseg
    simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at hfl hfw hreg hsing hseg
    obtain ⟨hcc, hE, htk, -⟩ := (segsOK_at hseg 0 (by simp)).2 kc rfl
    have hmk : la.cod.len = 1 := by simpa using hfl.symm
    obtain ⟨sm, hsm, hkm, -⟩ := decZ_some (o := ops P.sig 1) (L := LL P.sig 1)
      (dO := (dec P.sig 1).1) (dM := (dec P.sig 1).2) (d := m) hdm
    have hml : m.cospans.length = 1 := by rw [← hkm, hmk]
    have hE' : m.cospans[0]? = some kc.target := by simpa using hE
    obtain ⟨x, hx⟩ : ∃ x, m.cospans = [x] := by
      match e : m.cospans, hml with
      | [x], _ => exact ⟨x, rfl⟩
    rw [hx] at hE'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hE'
    refine ⟨sl, hsl, ?_, by simpa [segStart, segsWidth] using hcc, by rw [hx, hE'], hdX, hdm, hmk, ?_, ?_, hrc, ?_⟩
    · have := htk; simp only [segStart, List.take_zero, segsWidth, Nat.zero_add,
        List.drop_zero] at this
      rw [← this, List.take_of_length_le (by omega)]
    · simp [segsWidth, Seg.width] at hfw; omega
    · intro j hj
      have := hsing j hj
      have hid : (ops P.sig 1).idR = [] := rfl
      simp only [flatSing, Seg.sings, hid, List.append_nil] at this
      exact this
    · intro t ht
      rw [hreg t ht]
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · simp [segStart, segsWidth]
      · simp [segStart, segsWidth, Seg.width, hsrc]
  · cases hfs'
