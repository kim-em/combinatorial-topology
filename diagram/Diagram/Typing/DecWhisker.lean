module

public import Diagram.Typing.Whisker

/-!
# Diagram.Typing.DecWhisker — decoding whiskered codes

Splicing cones into a list of cospans is unchanged by cospans appended after it
(`spliceFwd_append`, `spliceBwd_append`). This is how rewrites act on a right-whiskered
1-diagram.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

section Splice

variable {D R : Type} (o : LevelOps D R)

theorem spliceFwd_append (cones : List (Cone R)) :
    ∀ (pos : Nat) (cs ws cs' : List (Cospan R)), spliceFwd o pos cones cs = .ok cs' →
      spliceFwd o pos cones (cs ++ ws) = .ok (cs' ++ ws) := by
  induction cones with
  | nil =>
    intro pos cs ws cs' h
    simp only [spliceFwd, Except.ok.injEq] at h ⊢; rw [h]
  | cons c cones ih =>
    intro pos cs ws cs' h
    simp only [spliceFwd] at h ⊢
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ↓reduceIte] at h
    have h2' : ¬ (cs ++ ws).length < c.index - pos + c.body.source.length := by
      simp only [List.length_append]; omega
    simp only [h2', ↓reduceIte]
    have hd : (cs ++ ws).drop (c.index - pos) = cs.drop (c.index - pos) ++ ws :=
      List.drop_append_of_le_length (by omega)
    have ht : (cs.drop (c.index - pos) ++ ws).take c.body.source.length =
        (cs.drop (c.index - pos)).take c.body.source.length :=
      List.take_append_of_le_length (by simp; omega)
    have hd2 : (cs.drop (c.index - pos) ++ ws).drop c.body.source.length =
        (cs.drop (c.index - pos)).drop c.body.source.length ++ ws :=
      List.drop_append_of_le_length (by simp; omega)
    rw [hd, ht, hd2]
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h ⊢
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [ih _ _ ws _ htl]
    simp [bind, Except.bind, pure, Except.pure, List.take_append_of_le_length (show
      c.index - pos ≤ cs.length by omega)]

theorem spliceBwd_append (cones : List (Cone R)) :
    ∀ (pos : Nat) (cs ws cs' : List (Cospan R)), spliceBwd o pos cones cs = .ok cs' →
      spliceBwd o pos cones (cs ++ ws) = .ok (cs' ++ ws) := by
  induction cones with
  | nil =>
    intro pos cs ws cs' h
    simp only [spliceBwd, Except.ok.injEq] at h ⊢; rw [h]
  | cons c cones ih =>
    intro pos cs ws cs' h
    simp only [spliceBwd] at h ⊢
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h ⊢
    rcases hdr : cs.drop (c.index - pos) with _ | ⟨t, rest⟩
    · rw [hdr] at h; simp [raise] at h
    rw [hdr] at h
    have hlen : c.index - pos < cs.length := by
      have := congrArg List.length hdr
      simp only [List.length_drop, List.length_cons] at this; omega
    have hd : (cs ++ ws).drop (c.index - pos) = t :: (rest ++ ws) := by
      rw [List.drop_append_of_le_length (by omega), hdr]; rfl
    rw [hd]
    simp only at h ⊢
    by_cases h3 : cs.length < c.index - pos + 1 ∨ t ≠ c.body.target
    · simp [h3, raise] at h
    have h3' : ¬ ((cs ++ ws).length < c.index - pos + 1 ∨ t ≠ c.body.target) := by
      simp only [List.length_append, not_or] at h3 ⊢; exact ⟨by omega, h3.2⟩
    simp only [h3, h3', ↓reduceIte] at h ⊢
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [ih _ _ ws _ htl]
    simp [bind, Except.bind, pure, Except.pure, List.take_append_of_le_length (show
      c.index - pos ≤ cs.length by omega)]

end Splice

section Segs

variable {R : Type}

theorem segsOf_append (m : Nat) (cones : List (Cone R)) :
    ∀ (pos k : Nat) (s : List (Seg R)), segsOf pos k cones = some s →
      segsOf pos (k + m) cones = some (s ++ List.replicate m .keep) := by
  induction cones with
  | nil =>
    intro pos k s h
    simp only [segsOf] at h ⊢
    by_cases hp : pos ≤ k
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show k + m - pos = (k - pos) + m by omega, List.replicate_add]
    · simp [hp] at h
  | cons c cones ih =>
    intro pos k s h
    simp only [segsOf] at h ⊢
    by_cases hp : pos ≤ c.index ∧ c.index + c.body.source.length ≤ k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)] at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hp.1, by omega⟩)]
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih _ _ _ ht]
      simp
    · simp [hp] at h

theorem expandSegs_append (idR : R) (ws : List (Cospan R)) :
    ∀ (s : List (Seg R)) (dom : List (Cospan R)), segsWidth s = dom.length →
      expandSegs idR (dom ++ ws) (s ++ List.replicate ws.length .keep) =
        expandSegs idR dom s ++ ws.map (idBody idR)
  | [], dom, h => by
    have : dom = [] := List.eq_nil_of_length_eq_zero (by simp [segsWidth] at h; omega)
    subst this
    simp only [List.nil_append, expandSegs]
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.length_cons, List.replicate_succ, expandSegs,
        List.map_cons, ih]
  | .keep :: s, dom, h => by
    match dom, h with
    | c :: dom, h =>
      simp only [segsWidth, Seg.width, List.length_cons] at h
      simp only [List.cons_append, expandSegs]
      rw [expandSegs_append idR ws s dom (by omega)]
    | [], h => simp [segsWidth, Seg.width] at h
  | .cone b :: s, dom, h => by
    simp only [segsWidth, Seg.width] at h
    simp only [List.cons_append, expandSegs]
    rw [List.drop_append_of_le_length (by omega),
      expandSegs_append idR ws s _ (by simp only [List.length_drop]; omega)]

theorem sparseToDense_append (idR : R) {dom ws : List (Cospan R)} {cones : List (Cone R)}
    {bs : List (ConeBody R)} (h : sparseToDense idR dom cones = some bs) :
    sparseToDense idR (dom ++ ws) cones = some (bs ++ ws.map (idBody idR)) := by
  unfold sparseToDense at h ⊢
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, segsOf_append ws.length cones 0 dom.length s hs]
  simp only [Option.map_some]
  rw [expandSegs_append idR ws s dom (by have := segsOf_width hs; omega)]

theorem bodiesMap_append (t : Nat) (a b : List (ConeBody R)) :
    bodiesMap t (a ++ b) = bodiesMap t a ++ bodiesMap (t + a.length) b := by
  induction a generalizing t with
  | nil => simp [bodiesMap]
  | cons x a ih =>
    simp only [List.cons_append, bodiesMap, ih, List.append_assoc, List.length_cons]
    congr 3; omega

theorem bodiesMap_idBody (idR : R) (t : Nat) (ws : List (Cospan R)) :
    bodiesMap t (ws.map (idBody idR)) = List.range' t ws.length := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, bodiesMap, idBody, 
      ih, List.length_cons, List.range'_succ]
    rfl

theorem flatMap_source_idBody (idR : R) (ws : List (Cospan R)) :
    (ws.map (idBody idR)).flatMap ConeBody.source = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, idBody, ih]; rfl

theorem flatMap_sing_idBody (idR : R) (ws : List (Cospan R)) :
    (ws.map (idBody idR)).flatMap ConeBody.sing = List.replicate ws.length idR := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatMap_cons, idBody, ih]; rfl

end Segs

/-! ## Decoding a rewrite of a right-whiskered 1-diagram -/

section DecMap

variable {D R : Type} [Inhabited D] (o : LevelOps D R) {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

/-- **A rewrite of `x` acts on `x` whiskered by `wc`** (identities decoded only on the
slices of `wc`) as the extension of its decoding by the
identity on the whiskering. -/
theorem decZM_append' {x : DiagN D R} {cones : List (Cone R)} {f : ZMap L}
    (hf : decZM o L dO dM x cones = some f) {wc : List (Cospan R)} {W : Zigzag L}
    (hX' : decZ o L dO dM ⟨x.source, x.cospans ++ wc⟩ = some (zappend f.dom W))
    (hY' : ∀ cs', spliceFwd o 0 cones x.cospans = .ok cs' →
      decZ o L dO dM ⟨x.source, cs' ++ wc⟩ = some (zappend f.cod W))
    (hsl' : ∀ sl, slicesAux o x.source x.cospans = .ok sl → ∃ sl2,
      slicesAux o x.source (x.cospans ++ wc) = .ok (sl ++ sl2) ∧
      (∀ j : Fin W.len, dO (sl2.getD (2 * j.val) default) = some (W.sing j)) ∧
      ∀ j : Fin W.len, dM (sl2.getD (2 * j.val) default) o.idR = some (L.id (W.sing j)))
    (hbl : ∀ bs, sparseToDense o.idR x.cospans cones = some bs →
      (bs.flatMap ConeBody.sing).length = (bs.flatMap ConeBody.source).length) :
    decZM o L dO dM ⟨x.source, x.cospans ++ wc⟩ cones = some (zmapR f W) := by
  obtain ⟨sl, cs', bs, hsl, hcs, hbs, hX, hY, hsing, -, hsingC, -⟩ := decZM_some hf
  have hlen : (bs.flatMap ConeBody.source).length = f.dom.len ∧ bs.length = f.cod.len := by
    unfold decZM at hf
    rw [hX, hcs, hsl, hbs] at hf
    dsimp only at hf
    rw [hY] at hf
    dsimp only at hf
    split at hf
    · assumption
    · cases hf
  obtain ⟨sl2, hsl2, -, hWid⟩ := hsl' sl hsl
  have hslen : sl.length = 2 * f.dom.len + 1 := by
    obtain ⟨-, -, hk, -⟩ := decZ_some hX
    rw [(slicesAux_spec hsl).1, hk]
  have hwl : wc.length = W.len := by
    obtain ⟨-, -, hk, -⟩ := decZ_some hX
    obtain ⟨-, -, hk', -⟩ := decZ_some hX'
    simp only [zappend, List.length_append] at hk'
    omega
  have hbl' := hbl bs hbs
  unfold decZM
  rw [hX', spliceFwd_append o cones 0 _ wc cs' hcs, hsl2, sparseToDense_append o.idR hbs]
  dsimp only
  rw [hY' cs' hcs]
  dsimp only
  have c1 : ((bs ++ wc.map (idBody o.idR)).flatMap ConeBody.source).length =
      (zappend f.dom W).len := by
    simp only [List.flatMap_append, flatMap_source_idBody, List.length_append, hlen.1, hwl]; rfl
  have c2 : (bs ++ wc.map (idBody o.idR)).length = (zappend f.cod W).len := by
    simp only [List.length_append, List.length_map, hlen.2, hwl]; rfl
  rw [dite_eq_left_of_eq_true (eq_true ⟨c1, c2⟩)]
  have hbm : bodiesMap 0 (bs ++ wc.map (idBody o.idR)) =
      bodiesMap 0 bs ++ List.range' bs.length wc.length := by
    rw [bodiesMap_append, bodiesMap_idBody, Nat.zero_add]
  have hbml : (bodiesMap 0 bs).length = f.dom.len := by rw [length_bodiesMap, hlen.1]
  have hsm : (fun j : Fin (zappend f.dom W).len => Fin.cast c2
      (denseMap (bs ++ wc.map (idBody o.idR)) (Fin.cast c1.symm j))) = extSing f W.len := by
    funext ⟨j, hj⟩
    apply Fin.ext
    simp only [Fin.val_cast, denseMap]
    simp only [hbm]
    unfold extSing
    split
    · rename_i h
      dsimp only at h ⊢
      rw [List.getElem_append_left (by omega)]
      have := hsing ⟨j, h⟩
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      exact this
    · rename_i h
      dsimp only at h ⊢
      rw [List.getElem_append_right (by omega), List.getElem_range', hbml, hlen.2]
      simp only [zappend] at hj
      omega
  have hsC : ∀ j : Fin (zappend f.dom W).len,
      dM ((sl ++ sl2).getD (2 * j.val + 1) default)
        (((bs ++ wc.map (idBody o.idR)).flatMap ConeBody.sing).getD j.val o.idR) =
        some ((zmapR f W).singC j) := by
    intro ⟨j, hj⟩
    simp only [List.flatMap_append, flatMap_sing_idBody, List.getD_eq_getElem?_getD]
    by_cases h : j < f.dom.len
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      have := hsingC ⟨j, h⟩
      simp only [List.getD_eq_getElem?_getD] at this
      rw [this]
      simp only [zmapR, h, ↓reduceDIte]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      rw [List.getElem?_replicate]
      simp only [zappend] at hj
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hbl', hlen.1]; omega))]
      have hk : j - f.dom.len < W.len := by omega
      have e1 := hWid ⟨j - f.dom.len, hk⟩
      simp only [List.getD_eq_getElem?_getD] at e1
      rw [show 2 * j + 1 - sl.length = 2 * (j - f.dom.len) by omega]
      simp only [Option.getD_some]
      rw [e1]
      simp only [zmapR, h, ↓reduceDIte]
  simp only [optFn_eq_some.mpr hsC, bind, Option.bind, pure]
  rw [hsm]
  rfl


/-- **A rewrite of `x` acts on `x` whiskered by `wc`** as the extension of its decoding by the
identity on the whiskering. -/
theorem decZM_append {x : DiagN D R} {cones : List (Cone R)} {f : ZMap L}
    (hf : decZM o L dO dM x cones = some f) {wc : List (Cospan R)} {W : Zigzag L}
    (hX' : decZ o L dO dM ⟨x.source, x.cospans ++ wc⟩ = some (zappend f.dom W))
    (hY' : ∀ cs', spliceFwd o 0 cones x.cospans = .ok cs' →
      decZ o L dO dM ⟨x.source, cs' ++ wc⟩ = some (zappend f.cod W))
    (hsl' : ∀ sl, slicesAux o x.source x.cospans = .ok sl → ∃ sl2,
      slicesAux o x.source (x.cospans ++ wc) = .ok (sl ++ sl2) ∧
      ∀ j : Fin W.len, dO (sl2.getD (2 * j.val) default) = some (W.sing j))
    (hid : ∀ s A, dO s = some A → dM s o.idR = some (L.id A))
    (hbl : ∀ bs, sparseToDense o.idR x.cospans cones = some bs →
      (bs.flatMap ConeBody.sing).length = (bs.flatMap ConeBody.source).length) :
    decZM o L dO dM ⟨x.source, x.cospans ++ wc⟩ cones = some (zmapR f W) :=
  decZM_append' o hf hX' hY' (fun sl hsl => by
    obtain ⟨sl2, h1, h2⟩ := hsl' sl hsl
    exact ⟨sl2, h1, h2, fun j => hid _ _ (h2 j)⟩) hbl

end DecMap

end Diagram.Typing
