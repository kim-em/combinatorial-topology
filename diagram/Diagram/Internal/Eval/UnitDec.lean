module

public import Diagram.Internal.Eval.Unit2

/-!
# Diagram.Internal.Eval.UnitDec — a unit strand is a degeneracy (PLAN §7.1 K1, §7.2 N4)

Deleting a unit strand from a 2-code does not change the normal form of its decoding: the
decoding `D` of the code is the target of a degeneracy out of the decoding `D₀` of the code with
the strand deleted, whose components insert the weak unit into every slice.

* `marked_topDeg`: in one 1-diagram, inserting a weak unit is a top-level degeneracy (`insDeg`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core Diagram.Typing Diagram.Theory.Shape Diagram.Theory.Normalize.Relative

variable {sig : Signature}

/-- **In one 1-diagram, inserting a weak unit is a top-level degeneracy.** -/
theorem marked_topDeg (hL : LabelLawful sig) {r r₀ : Diag 1} {p : Nat} (hm : Marked r r₀ p)
    (hr : (ops sig 1).checkD r = .ok ()) {R R₀ : Zigzag (labLevel sig)}
    (hR : decD sig 1 r = some R) (hR₀ : decD sig 1 r₀ = some R₀) :
    ∃ hlen : R.len = R₀.len + 1, p ≤ R₀.len ∧ TopDeg (insDeg (labLevel sig) R₀ R hlen p) := by
  let _ := Diagram.Internal.instInhabitedDiag 0
  obtain ⟨src, a, b, e1, e2, rfl⟩ := hm
  change r = (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) at e1
  change r₀ = (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) at e2
  subst e1 e2
  have hr₀ := checkD_drop (o := ops sig 0) fwd0_u0 bwd0_u0 (Diagram.Internal.fwdSound_ops0 sig) hr
  change (do (ops sig 0).checkD src; walkCheck (ops sig 0) 0 src (a ++ u0 :: b)) =
    Except.ok () at hr
  obtain ⟨w, hsrc, hw⟩ := bind_ok.mp hr
  cases w
  obtain ⟨sl, hsl, hok⟩ := (walk_ok_iff (fwdSound_ops sig 0) 0 src _).mp ⟨hsrc, hw⟩
  obtain ⟨sl₀, hsl₀⟩ := slicesAux_mark_inv (D := Diag 0) (o := ops sig 0) u0 fwd0_u0 bwd0_u0 a b src sl hsl
  have e := slicesAux_mark (D := Diag 0) (o := ops sig 0) u0 fwd0_u0 bwd0_u0 a b src sl₀ hsl₀
  rw [hsl] at e
  obtain rfl := Except.ok.inj e
  have hlen₀ : sl₀.length = 2 * (a.length + b.length) + 1 := by
    rw [(slicesAux_spec hsl₀).1]; simp
  obtain ⟨sl', hsl', hk, hreg, hsing, hfwd, hbwd⟩ := decZ_some (o := ops sig 0)
    (L := labLevel sig) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
    (d := (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0)) hR
  obtain ⟨sl'', hsl'', hk₀, hreg₀, hsing₀, hfwd₀, hbwd₀⟩ := decZ_some (o := ops sig 0)
    (L := labLevel sig) (dO := (dec sig 0).1) (dM := (dec sig 0).2)
    (d := (⟨src, a ++ b⟩ : DiagN Cell0 Rew0)) hR₀
  obtain rfl := Except.ok.inj (hsl'.symm.trans hsl)
  have e₀ : sl'' = sl₀ := Except.ok.inj (hsl''.symm.trans hsl₀)
  subst sl''
  have hkD : R.len = a.length + b.length + 1 := by
    have : R.len = (a ++ u0 :: b).length := hk
    simp only [List.length_append, List.length_cons] at this; omega
  have hkD₀ : R₀.len = a.length + b.length := by
    have : R₀.len = (a ++ b).length := hk₀
    simp only [List.length_append] at this; omega
  have hm : R.len = R₀.len + 1 := by omega
  have hp : 2 * a.length + 1 ≤ sl₀.length := by omega
  have hS := sound_ops hL 0
  have hLL := lawful_labLevel hL
  obtain ⟨X, hX, h⟩ := (sound_ops hL 1).obj (⟨src, a ++ u0 :: b⟩ : DiagN Cell0 Rew0) hr
  have eX : X = R := Option.some.inj (hX.symm.trans hR)
  subst X
  obtain ⟨X₀, hX₀, h₀⟩ := (sound_ops hL 1).obj (⟨src, a ++ b⟩ : DiagN Cell0 Rew0) hr₀
  have eX₀ : X₀ = R₀ := Option.some.inj (hX₀.symm.trans hR₀)
  subst X₀
  refine ⟨hm, by omega, ?_⟩
  refine insDeg_topDeg (L := labLevel sig) hLL (D₀ := R₀) (D := R) (hm := hm)
    (k := a.length) h₀ h (by omega) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact some_congr2 (f := fun x (_ : Unit) => (dec sig 0).1 x) (b := ()) (b' := ()) (hreg i)
      (hreg₀ ⟨underAt a.length i.val, by have := i.isLt; unfold underAt; split <;> omega⟩)
      (ins2_reg sl₀ a.length hp i.val) rfl
  · intro j
    exact some_congr2 (f := fun x (_ : Unit) => (dec sig 0).1 x) (b := ()) (b' := ()) (hsing _)
      (hsing₀ j) (ins2_sing sl₀ a.length hp j.val) rfl
  · intro j
    exact some_congr2 (hfwd _) (hfwd₀ j) (ins2_fwd sl₀ a.length hp j.val)
      (congrArg Cospan.fwd (getElem_del a b u0 j.val (by simp; omega)).symm)
  · intro j
    exact some_congr2 (hbwd _) (hbwd₀ j) (ins2_bwd sl₀ a.length hp j.val)
      (congrArg Cospan.bwd (getElem_del a b u0 j.val (by simp; omega)).symm)
  · have eI : (a ++ u0 :: b)[a.length] = u0 := by simp
    exact some_congr2 (hfwd ⟨a.length, by omega⟩)
      (hS.decId _ _ (hok.reg_ok a.length (by simp)) (hreg ⟨a.length, by omega⟩)) rfl
      (congrArg Cospan.fwd eI)
  · have eI : (a ++ u0 :: b)[a.length] = u0 := by simp
    exact some_congr2 (hbwd ⟨a.length, by omega⟩)
      (hS.decId _ _ (hok.reg_ok (a.length + 1) (by simp)) (hreg ⟨a.length + 1, by omega⟩)) rfl
      (congrArg Cospan.bwd eI)

/-! ## The square: a rewrite commutes with inserting the unit -/

section Square

variable {L : Level}

/-- **A rewrite that carries the inserted unit commutes with the insertions.** If `F` restricts
to `F₀` away from the inserted units (singular map and witnesses), then inserting the unit before
`F₀` is inserting it after `F`. -/
theorem comp_ins_square (hL : Lawful L) {F₀ F : ZMap L} (hF₀ : F₀.OK) (hF : F.OK)
    (hg₀ : ∀ i, F₀.regC i = L.id (F₀.dom.reg (F₀.reg i)))
    (hg : ∀ i, F.regC i = L.id (F.dom.reg (F.reg i)))
    (hmR : F.dom.len = F₀.dom.len + 1) (hmS : F.cod.len = F₀.cod.len + 1) {p q : Nat}
    (hTR : TopDeg (insDeg L F₀.dom F.dom hmR p)) (hTS : TopDeg (insDeg L F₀.cod F.cod hmS q))
    (hsing : ∀ j, F.sing (skipAt F₀.dom.len p F.dom.len hmR j) =
      skipAt F₀.cod.len q F.cod.len hmS (F₀.sing j))
    (hsingC : ∀ j, F.singC (skipAt F₀.dom.len p F.dom.len hmR j) = F₀.singC j) :
    ZMap.comp F₀ (insDeg L F₀.cod F.cod hmS q) = ZMap.comp (insDeg L F₀.dom F.dom hmR p) F := by
  unfold ZMap.comp
  rw [dif_pos (show F₀.cod.len = (insDeg L F₀.cod F.cod hmS q).dom.len from rfl),
    dif_pos (show (insDeg L F₀.dom F.dom hmR p).cod.len = F.dom.len from rfl)]
  simp only [insDeg, Fin.cast_eq_self]
  have hs : (fun j => skipAt F₀.cod.len q F.cod.len hmS (F₀.sing j)) =
      fun j => F.sing (skipAt F₀.dom.len p F.dom.len hmR j) := funext fun j => (hsing j).symm
  congr 1
  · funext i
    rw [hF₀.reg_eq, hF.reg_eq]
    rw [← regDual_comp (skipAt_strictMono _ _ _ _).monotone, ← regDual_comp hF.mono, hs]
  · funext j
    rw [hsingC j]
    have h1 := hL.comp_id _ (hF₀.singC_ok j)
    rw [hF₀.singC_tgt] at h1
    have h2 := hL.id_comp _ (hF₀.singC_ok j)
    rw [hF₀.singC_src] at h2
    rw [h1, h2]
  · funext i
    have eA := hF₀.regC_tgt (regDual (skipAt F₀.cod.len q F.cod.len hmS) i)
    rw [hg₀, hL.tgt_id] at eA
    have eS := hTS.reg_eq hL i
    have eR := hTR.reg_eq hL (F.reg i)
    have eD := hF.regC_tgt i
    rw [hg, hL.tgt_id] at eD
    simp only [insDeg] at eS eR
    rw [hg₀, hg, eA, ← eS, ← eR, eD]

end Square

/-! ## Dense bodies of a rewrite that carries a marked cospan -/

section Segs

variable {R : Type}

theorem segsOf_index : ∀ (ks : List (Cone R)) (pos k : Nat) (S : List (Seg R)),
    segsOf pos k ks = some S → ∀ c ∈ ks, pos ≤ c.index ∧ c.index + c.body.source.length ≤ k
  | [], _, _, _, _ => by simp
  | c :: ks, pos, k, S, h => by
    simp only [segsOf] at h
    split at h
    · rename_i hc
      obtain ⟨T, hT, -⟩ := Option.map_eq_some_iff.mp h
      have ih := segsOf_index ks _ _ _ hT
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := ih c' hc'; omega
    · cases h

theorem segsOf_dec : ∀ (ks : List (Cone R)) (pos k : Nat), (∀ c ∈ ks, 1 ≤ c.index) →
    1 ≤ k → segsOf pos (k - 1) (ks.map Cone.dec) = segsOf (pos + 1) k ks
  | [], pos, k, _, hk => by
    simp only [List.map_nil, segsOf]
    by_cases h : pos + 1 ≤ k
    · rw [if_pos (by omega), if_pos h, show k - 1 - pos = k - (pos + 1) by omega]
    · rw [if_neg (by omega), if_neg h]
  | c :: ks, pos, k, hi, hk => by
    have hc := hi c List.mem_cons_self
    simp only [List.map_cons, segsOf, Cone.dec]
    have e : (pos ≤ c.index - 1 ∧ c.index - 1 + c.body.source.length ≤ k - 1) ↔
        (pos + 1 ≤ c.index ∧ c.index + c.body.source.length ≤ k) := by omega
    by_cases h : pos + 1 ≤ c.index ∧ c.index + c.body.source.length ≤ k
    · rw [if_pos (e.mpr h), if_pos h]
      have ih := segsOf_dec ks (c.index - 1 + c.body.source.length) k
        (fun c' hc' => hi c' (List.mem_cons_of_mem _ hc')) hk
      rw [ih, show c.index - 1 + c.body.source.length + 1 = c.index + c.body.source.length by omega,
        show c.index - 1 - pos = c.index - (pos + 1) by omega]
    · rw [if_neg (fun h' => h (e.mp h')), if_neg h]

theorem segsWidth_append (a b : List (Seg R)) : segsWidth (a ++ b) = segsWidth a + segsWidth b := by
  induction a with
  | nil => simp [segsWidth]
  | cons x a ih => simp only [List.cons_append, segsWidth, ih]; omega

theorem segsWidth_replicate (n : Nat) : segsWidth (List.replicate n (Seg.keep : Seg R)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, segsWidth, Seg.width, ih]; omega

/-- **The segments of a rewrite that carries a marked position** `P`: a `keep` at `P`, and the
segments of the lowered rewrite on either side. -/
theorem segs_drop : ∀ (ks : List (Cone R)) (pos k : Nat) (S : List (Seg R)) (P : Nat),
    pos ≤ P → P < k → (∀ c ∈ ks, c.index + c.body.source.length ≤ P ∨ P < c.index) →
    segsOf pos k ks = some S →
    ∃ S₁ S₂, S = S₁ ++ .keep :: S₂ ∧ segsWidth S₁ = P - pos ∧
      segsOf pos (k - 1) (dropC P ks) = some (S₁ ++ S₂) ∧ S₁.length = posF pos (P - pos) ks
  | [], pos, k, S, P, h1, h2, _, h => by
    simp only [segsOf] at h
    rw [if_pos (by omega)] at h
    obtain rfl := (Option.some.inj h).symm
    refine ⟨List.replicate (P - pos) .keep, List.replicate (k - P - 1) .keep, ?_,
      segsWidth_replicate _, ?_, by simp [posF]⟩
    · rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
    · simp only [dropC, List.map_nil, segsOf]
      rw [if_pos (by omega), ← List.replicate_add]; congr 2; omega
  | c :: ks, pos, k, S, P, h1, h2, hs, h => by
    have hidx := segsOf_index _ _ _ _ h
    simp only [segsOf] at h
    split at h
    · rename_i hc
      obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases hs c List.mem_cons_self with hl | hr
      · obtain ⟨T₁, T₂, rfl, hw, hT', hlen⟩ := segs_drop ks _ _ _ P hl h2
          (fun c' hc' => hs c' (List.mem_cons_of_mem _ hc')) hT
        refine ⟨List.replicate (c.index - pos) .keep ++ .cone c.body :: T₁, T₂, by simp, ?_, ?_, ?_⟩
        · rw [segsWidth_append, segsWidth_replicate]
          simp only [segsWidth, Seg.width]; omega
        · rw [dropC_cons, if_neg (by omega)]
          simp only [segsOf]
          rw [if_pos ⟨hc.1, by omega⟩, hT']
          simp
        · simp only [posF, List.length_append, List.length_replicate, List.length_cons, hlen]
          rw [if_pos (by omega)]
          rw [show P - pos - (c.index - pos) - c.body.source.length =
            P - (c.index + c.body.source.length) by omega]
          omega
      · have hall : ∀ c' ∈ c :: ks, P < c'.index := by
          intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact hr
          · have := segsOf_index _ _ _ _ hT c' hc'; omega
        refine ⟨List.replicate (P - pos) .keep,
          List.replicate (c.index - pos - (P - pos) - 1) .keep ++ .cone c.body :: T, ?_,
          segsWidth_replicate _, ?_, ?_⟩
        · have e : List.replicate (c.index - pos) (Seg.keep : Seg R) =
              List.replicate (P - pos) .keep ++ .keep ::
                List.replicate (c.index - pos - (P - pos) - 1) .keep := by
            rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
          rw [e]; simp
        · rw [dropC_all hall, segsOf_dec _ _ _ (fun c' hc' => by have := hall c' hc'; omega)
            (by omega)]
          simp only [segsOf]
          rw [if_pos ⟨by omega, hc.2⟩, hT]
          simp only [Option.map_some, Option.some.injEq]
          rw [← List.append_assoc, ← List.replicate_add]
          congr 2; omega
        · simp only [posF]; rw [if_neg (by omega)]; simp
    · cases h

theorem segs_cone_mem : ∀ {ks : List (Cone R)} {pos k : Nat} {S : List (Seg R)},
    segsOf pos k ks = some S → ∀ b, Seg.cone b ∈ S → ∃ c ∈ ks, c.body = b
  | [], pos, k, S, h, b, hb => by
    simp only [segsOf] at h
    split at h
    · obtain rfl := (Option.some.inj h).symm
      simp at hb
    · cases h
  | c :: ks, pos, k, S, h, b, hb => by
    simp only [segsOf] at h
    split at h
    · obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hb
      rcases hb with ⟨-, h'⟩ | h' | h'
      · cases h'
      · cases h'; exact ⟨c, List.mem_cons_self, rfl⟩
      · obtain ⟨c', hc', e⟩ := segs_cone_mem hT b h'
        exact ⟨c', List.mem_cons_of_mem _ hc', e⟩
    · cases h

theorem expandSegs_split (idR : R) : ∀ (S₁ S₂ : List (Seg R)) (dom dom' : List (Cospan R)),
    segsWidth S₁ = dom.length →
    expandSegs idR (dom ++ dom') (S₁ ++ S₂) = expandSegs idR dom S₁ ++ expandSegs idR dom' S₂
  | [], S₂, dom, dom', h => by
    have : dom = [] := List.eq_nil_of_length_eq_zero (by simp [segsWidth] at h; omega)
    subst this; rfl
  | .keep :: S₁, S₂, dom, dom', h => by
    match dom, h with
    | c :: dom, h =>
      simp only [segsWidth, Seg.width, List.length_cons] at h
      simp only [List.cons_append, expandSegs]
      rw [expandSegs_split idR S₁ S₂ dom dom' (by omega)]
    | [], h => simp [segsWidth, Seg.width] at h
  | .cone b :: S₁, S₂, dom, dom', h => by
    simp only [segsWidth, Seg.width] at h
    simp only [List.cons_append, expandSegs]
    rw [List.drop_append_of_le_length (by omega),
      expandSegs_split idR S₁ S₂ _ dom' (by simp only [List.length_drop]; omega)]

theorem expandSegs_lens (idR : R) : ∀ (S : List (Seg R)) (dom : List (Cospan R)),
    segsWidth S = dom.length →
    (expandSegs idR dom S).length = S.length ∧
      ((expandSegs idR dom S).flatMap ConeBody.source).length = segsWidth S ∧
      ((∀ b, Seg.cone b ∈ S → b.sing.length = b.source.length) →
        ((expandSegs idR dom S).flatMap ConeBody.sing).length = segsWidth S)
  | [], dom, _ => by simp [expandSegs, segsWidth]
  | .keep :: S, dom, h => by
    match dom, h with
    | c :: dom, h =>
      simp only [segsWidth, Seg.width, List.length_cons] at h
      obtain ⟨h1, h2, h3⟩ := expandSegs_lens idR S dom (by omega)
      have e1 : (expandSegs idR (c :: dom) (.keep :: S)) = idBody idR c :: expandSegs idR dom S := rfl
      rw [e1]
      refine ⟨by simp [h1], ?_, fun hb => ?_⟩
      · simp only [List.flatMap_cons, List.length_append, h2, idBody, segsWidth, Seg.width]
        simp
      · simp only [List.flatMap_cons, List.length_append,
          h3 (fun b h => hb b (List.mem_cons_of_mem _ h)), idBody, segsWidth, Seg.width]
        simp
    | [], h => simp [segsWidth, Seg.width] at h
  | .cone b :: S, dom, h => by
    simp only [segsWidth, Seg.width] at h
    obtain ⟨h1, h2, h3⟩ := expandSegs_lens idR S (dom.drop b.source.length)
      (by simp only [List.length_drop]; omega)
    have e1 : (expandSegs idR dom (.cone b :: S)) =
        b :: expandSegs idR (dom.drop b.source.length) S := by
      cases dom <;> rfl
    rw [e1]
    refine ⟨by simp [h1], ?_, fun hb => ?_⟩
    · simp only [List.flatMap_cons, List.length_append, h2, segsWidth, Seg.width]
    · simp only [List.flatMap_cons, List.length_append,
        h3 (fun b h => hb b (List.mem_cons_of_mem _ h)), segsWidth, Seg.width,
        hb b List.mem_cons_self]

theorem bodiesMap_succ : ∀ (t : Nat) (B : List (ConeBody R)),
    bodiesMap (t + 1) B = (bodiesMap t B).map (· + 1)
  | _, [] => rfl
  | t, b :: B => by
    simp only [bodiesMap, bodiesMap_succ (t + 1) B, List.map_append, List.map_replicate]

end Segs

end Diagram.Internal.Eval
