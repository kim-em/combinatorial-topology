module

public import Diagram.Typing.RewMap
public import Diagram.Typing.WhiskerOpL

/-!
# Diagram.Typing.DecWhiskerL — decoding left-whiskered codes

Cospans prepended before a list of cospans move every cone up by their number (`shiftC`).
Splicing (`spliceFwd_prepend`, `spliceBwd_prepend`), the segments and the dense bodies
(`sparseToDense_prepend`) commute with this, and a rewrite of `x` acts on `ws ++ x` as the
extension of its decoding by the identity below (`decZM_prepend`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {R : Type}

/-- Move every cone up by `k`. -/
def shiftC (k : Nat) (cones : List (Cone R)) : List (Cone R) :=
  cones.map fun c => ⟨c.index + k, c.body⟩

theorem shiftC_cons (k : Nat) (c : Cone R) (cones : List (Cone R)) :
    shiftC k (c :: cones) = ⟨c.index + k, c.body⟩ :: shiftC k cones := rfl

section Splice

variable {D : Type} (o : LevelOps D R)

theorem spliceFwd_shift (k : Nat) : ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceFwd o pos cones cs = .ok cs' → spliceFwd o (pos + k) (shiftC k cones) cs = .ok cs'
  | [], pos, cs, cs', h => h
  | c :: cones, pos, cs, cs', h => by
    simp only [spliceFwd] at h
    rw [shiftC_cons]
    simp only [spliceFwd]
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    simp only [show ¬ c.index + k < pos + k by omega, ↓reduceIte, Nat.add_sub_add_right]
    split at h
    · simp [raise] at h
    rename_i h2
    simp only [h2, ↓reduceIte]
    split at h
    · simp [raise] at h
    rename_i h3
    split
    · rename_i h3'
      rw [Nat.add_sub_add_right] at h3'
      exact absurd h3' h3
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    have := spliceFwd_shift k cones _ _ _ htl
    rw [show c.index + k + c.body.source.length = c.index + c.body.source.length + k by omega,
      this]
    exact h

theorem spliceBwd_shift (k : Nat) : ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceBwd o pos cones cs = .ok cs' → spliceBwd o (pos + k) (shiftC k cones) cs = .ok cs'
  | [], pos, cs, cs', h => h
  | c :: cones, pos, cs, cs', h => by
    simp only [spliceBwd] at h
    rw [shiftC_cons]
    simp only [spliceBwd]
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h
    simp only [show ¬ c.index + k < pos + k by omega, ↓reduceIte, Nat.add_sub_add_right]
    split at h
    · rename_i t rest _
      split at h
      · simp [raise] at h
      rename_i h3
      split
      · rename_i h3'
        rw [Nat.add_sub_add_right] at h3'
        exact absurd h3' h3
      obtain ⟨tl, htl, h⟩ := bind_ok.mp h
      have := spliceBwd_shift k cones _ _ _ htl
      rw [show c.index + k + c.body.source.length = c.index + c.body.source.length + k by omega,
        this]
      exact h
    · simp [raise] at h

theorem spliceFwd_prepend {cones : List (Cone R)} {cs cs' : List (Cospan R)}
    (h : spliceFwd o 0 cones cs = .ok cs') (ws : List (Cospan R)) :
    spliceFwd o 0 (shiftC ws.length cones) (ws ++ cs) = .ok (ws ++ cs') := by
  match cones, h with
  | [], h =>
    simp only [shiftC, List.map_nil, spliceFwd, Except.ok.injEq] at h ⊢; rw [h]
  | c :: cones, h =>
    simp only [spliceFwd] at h
    rw [shiftC_cons]
    simp only [spliceFwd]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at h ⊢
    split at h
    · simp [raise] at h
    rename_i h2
    have h2' : ¬ (ws ++ cs).length < c.index + ws.length + c.body.source.length := by
      simp only [List.length_append]; omega
    simp only [h2', ↓reduceIte]
    have hd : (ws ++ cs).drop (c.index + ws.length) = cs.drop c.index := by
      rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
    simp only [hd]
    split at h
    · simp [raise] at h
    rename_i h3
    split
    · rename_i h3'
      simp only [hd] at h3'
      exact absurd h3' h3
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := spliceFwd_shift o ws.length cones _ _ _ htl
    rw [show c.index + ws.length + c.body.source.length =
      c.index + c.body.source.length + ws.length by omega, this]
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    rw [Nat.add_comm, List.take_add, List.take_left, List.drop_left, List.append_assoc]

theorem spliceBwd_prepend {cones : List (Cone R)} {cs cs' : List (Cospan R)}
    (h : spliceBwd o 0 cones cs = .ok cs') (ws : List (Cospan R)) :
    spliceBwd o 0 (shiftC ws.length cones) (ws ++ cs) = .ok (ws ++ cs') := by
  match cones, h with
  | [], h =>
    simp only [shiftC, List.map_nil, spliceBwd, Except.ok.injEq] at h ⊢; rw [h]
  | c :: cones, h =>
    simp only [spliceBwd] at h
    rw [shiftC_cons]
    simp only [spliceBwd]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at h ⊢
    have hd : (ws ++ cs).drop (c.index + ws.length) = cs.drop c.index := by
      rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
    simp only [hd]
    split at h
    · rename_i t rest _
      split at h
      · simp [raise] at h
      rename_i h3
      have h3' : ¬ ((ws ++ cs).length < c.index + ws.length + 1 ∨ t ≠ c.body.target) := by
        simp only [List.length_append, not_or] at h3 ⊢; exact ⟨by omega, h3.2⟩
      simp only [h3', ↓reduceIte]
      obtain ⟨tl, htl, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have := spliceBwd_shift o ws.length cones _ _ _ htl
      rw [show c.index + ws.length + c.body.source.length =
        c.index + c.body.source.length + ws.length by omega, this]
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      rw [Nat.add_comm, List.take_add, List.take_left, List.drop_left]
      simp only [List.append_assoc]
    · simp [raise] at h

end Splice

section Segs

theorem segsOf_shift (m : Nat) : ∀ (cones : List (Cone R)) (pos k : Nat),
    segsOf (pos + m) (k + m) (shiftC m cones) = segsOf pos k cones
  | [], pos, k => by
    simp only [shiftC, List.map_nil, segsOf]
    rw [show k + m - (pos + m) = k - pos by omega]
    simp only [Nat.add_le_add_iff_right]
  | c :: cones, pos, k => by
    rw [shiftC_cons]
    simp only [segsOf]
    rw [show c.index + m + c.body.source.length = c.index + c.body.source.length + m by omega,
      segsOf_shift m cones, show c.index + m - (pos + m) = c.index - pos by omega]
    congr 1
    simp only [eq_iff_iff]
    omega

theorem segsOf_prepend (m : Nat) (cones : List (Cone R)) (k : Nat) :
    segsOf 0 (m + k) (shiftC m cones) = (segsOf 0 k cones).map (List.replicate m .keep ++ ·) := by
  match cones with
  | [] =>
    simp only [shiftC, List.map_nil, segsOf, Nat.zero_le, ↓reduceIte, Option.map_some,
      Nat.sub_zero, List.replicate_add]
  | c :: cones =>
    rw [shiftC_cons]
    simp only [segsOf]
    rw [show c.index + m + c.body.source.length = c.index + c.body.source.length + m by omega,
      show m + k = k + m by omega, segsOf_shift m cones]
    by_cases hp : 0 ≤ c.index ∧ c.index + c.body.source.length ≤ k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Nat.zero_le _, by omega⟩), ite_eq_left_of_eq_true _ _ (eq_true hp),
        Option.map_map]
      congr 1
      funext s
      simp only [Function.comp, Nat.sub_zero, List.replicate_add, List.append_assoc]
      rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add,
        Nat.add_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false hp)]; rfl

theorem expandSegs_prepend (idR : R) (ws : List (Cospan R)) (dom : List (Cospan R))
    (s : List (Seg R)) :
    expandSegs idR (ws ++ dom) (List.replicate ws.length .keep ++ s) =
      ws.map (idBody idR) ++ expandSegs idR dom s := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.cons_append, List.length_cons, List.replicate_succ, expandSegs, ih,
      List.map_cons]

theorem sparseToDense_prepend (idR : R) {dom : List (Cospan R)} {cones : List (Cone R)}
    {bs : List (ConeBody R)} (h : sparseToDense idR dom cones = some bs) (ws : List (Cospan R)) :
    sparseToDense idR (ws ++ dom) (shiftC ws.length cones) = some (ws.map (idBody idR) ++ bs) := by
  unfold sparseToDense at h ⊢
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_append, segsOf_prepend, hs]
  simp only [Option.map_some, expandSegs_prepend]

theorem bodiesMap_add (m : Nat) : ∀ (t : Nat) (bs : List (ConeBody R)),
    bodiesMap (t + m) bs = (bodiesMap t bs).map (· + m)
  | _, [] => rfl
  | t, b :: bs => by
    simp only [bodiesMap, List.map_append, List.map_replicate]
    rw [show t + m + 1 = t + 1 + m by omega, bodiesMap_add m (t + 1) bs]

end Segs

/-! ## Decoding a rewrite of a left-whiskered 1-diagram -/

section DecMap

variable {D : Type} [Inhabited D] (o : LevelOps D R) {L : Level}
  {dO : D → Option L.Obj} {dM : D → R → Option L.Mor}

/-- **A rewrite of `x` acts on `x` whiskered on the left by `ws`** (identities decoded only on
the slices of `ws`) as the extension of its
decoding by the identity below. -/
theorem decZM_prepend' {x : DiagN D R} {cones : List (Cone R)} {f : ZMap L}
    (hf : decZM o L dO dM x cones = some f) {w0 : D} {ws : List (Cospan R)} {W : Zigzag L}
    (hX' : decZ o L dO dM ⟨w0, ws ++ x.cospans⟩ = some (zappend W f.dom))
    (hY' : ∀ cs', spliceFwd o 0 cones x.cospans = .ok cs' →
      decZ o L dO dM ⟨w0, ws ++ cs'⟩ = some (zappend W f.cod))
    (hsl' : ∀ sl, slicesAux o x.source x.cospans = .ok sl → ∃ slw,
      slicesAux o w0 (ws ++ x.cospans) = .ok (slw ++ sl.tail) ∧ slw.length = 2 * W.len + 1 ∧
      (∀ j : Fin W.len, dO (slw.getD (2 * j.val + 1) default) = some (W.sing j)) ∧
      ∀ j : Fin W.len, dM (slw.getD (2 * j.val + 1) default) o.idR = some (L.id (W.sing j)))
    (hbl : ∀ bs, sparseToDense o.idR x.cospans cones = some bs →
      (bs.flatMap ConeBody.sing).length = (bs.flatMap ConeBody.source).length) :
    decZM o L dO dM ⟨w0, ws ++ x.cospans⟩ (shiftC ws.length cones) = some (zmapL f W) := by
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
  obtain ⟨slw, hslw, hslwl, -, hWid⟩ := hsl' sl hsl
  have hslen : sl.length = 2 * f.dom.len + 1 := by
    obtain ⟨-, -, hk, -⟩ := decZ_some hX
    rw [(slicesAux_spec hsl).1, hk]
  have hwl : ws.length = W.len := by
    obtain ⟨-, -, hk, -⟩ := decZ_some hX
    obtain ⟨-, -, hk', -⟩ := decZ_some hX'
    simp only [zappend, List.length_append] at hk'
    omega
  have hbl' := hbl bs hbs
  unfold decZM
  rw [hX', spliceFwd_prepend o hcs ws, hslw, sparseToDense_prepend o.idR hbs ws]
  dsimp only
  rw [hY' cs' hcs]
  dsimp only
  have c1 : ((ws.map (idBody o.idR) ++ bs).flatMap ConeBody.source).length =
      (zappend W f.dom).len := by
    simp only [List.flatMap_append, flatMap_source_idBody, List.length_append, hlen.1, hwl]; rfl
  have c2 : (ws.map (idBody o.idR) ++ bs).length = (zappend W f.cod).len := by
    simp only [List.length_append, List.length_map, hlen.2, hwl]; rfl
  rw [dite_eq_left_of_eq_true (eq_true ⟨c1, c2⟩)]
  have hbm : bodiesMap 0 (ws.map (idBody o.idR) ++ bs) =
      List.range' 0 ws.length ++ (bodiesMap 0 bs).map (· + ws.length) := by
    rw [bodiesMap_append, bodiesMap_idBody, List.length_map, Nat.zero_add,
      show ws.length = 0 + ws.length from (Nat.zero_add _).symm, bodiesMap_add]
    simp only [Nat.zero_add]
  have hbml : (bodiesMap 0 bs).length = f.dom.len := by rw [length_bodiesMap, hlen.1]
  have hsm : (fun j : Fin (zappend W f.dom).len => Fin.cast c2
      (denseMap (ws.map (idBody o.idR) ++ bs) (Fin.cast c1.symm j))) = extSingL f W.len := by
    funext ⟨j, hj⟩
    apply Fin.ext
    simp only [Fin.val_cast, denseMap]
    simp only [hbm]
    unfold extSingL
    split
    · rename_i h
      dsimp only at h ⊢
      rw [List.getElem_append_left (by simp; omega), List.getElem_range']
      omega
    · rename_i h
      dsimp only at h ⊢
      simp only [zappend] at hj
      rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      have := hsing ⟨j - W.len, by omega⟩
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
      simp only [List.length_range', hwl]
      rw [this]
      omega
  have hsC : ∀ j : Fin (zappend W f.dom).len,
      dM ((slw ++ sl.tail).getD (2 * j.val + 1) default)
        (((ws.map (idBody o.idR) ++ bs).flatMap ConeBody.sing).getD j.val o.idR) =
        some ((zmapL f W).singC j) := by
    intro ⟨j, hj⟩
    simp only [List.flatMap_append, flatMap_sing_idBody, List.getD_eq_getElem?_getD]
    simp only [zappend] at hj
    by_cases h : j < W.len
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      have e1 := hWid ⟨j, h⟩
      simp only [List.getD_eq_getElem?_getD] at e1
      simp only [Option.getD_some]
      rw [e1]
      simp only [zmapL, h, ↓reduceDIte]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega),
        List.getElem?_tail, List.length_replicate]
      have := hsingC ⟨j - W.len, by omega⟩
      simp only [List.getD_eq_getElem?_getD] at this
      rw [show 2 * j + 1 - slw.length + 1 = 2 * (j - W.len) + 1 by omega,
        show j - ws.length = j - W.len by omega, this]
      simp only [zmapL, h, ↓reduceDIte]
  simp only [optFn_eq_some.mpr hsC, bind, Option.bind, pure]
  rw [hsm]
  rfl


/-- **A rewrite of `x` acts on `x` whiskered on the left by `ws`** as the extension of its
decoding by the identity below. -/
theorem decZM_prepend {x : DiagN D R} {cones : List (Cone R)} {f : ZMap L}
    (hf : decZM o L dO dM x cones = some f) {w0 : D} {ws : List (Cospan R)} {W : Zigzag L}
    (hX' : decZ o L dO dM ⟨w0, ws ++ x.cospans⟩ = some (zappend W f.dom))
    (hY' : ∀ cs', spliceFwd o 0 cones x.cospans = .ok cs' →
      decZ o L dO dM ⟨w0, ws ++ cs'⟩ = some (zappend W f.cod))
    (hsl' : ∀ sl, slicesAux o x.source x.cospans = .ok sl → ∃ slw,
      slicesAux o w0 (ws ++ x.cospans) = .ok (slw ++ sl.tail) ∧ slw.length = 2 * W.len + 1 ∧
      ∀ j : Fin W.len, dO (slw.getD (2 * j.val + 1) default) = some (W.sing j))
    (hid : ∀ s A, dO s = some A → dM s o.idR = some (L.id A))
    (hbl : ∀ bs, sparseToDense o.idR x.cospans cones = some bs →
      (bs.flatMap ConeBody.sing).length = (bs.flatMap ConeBody.source).length) :
    decZM o L dO dM ⟨w0, ws ++ x.cospans⟩ (shiftC ws.length cones) = some (zmapL f W) :=
  decZM_prepend' o hf hX' hY' (fun sl hsl => by
    obtain ⟨slw, h1, h2, h3⟩ := hsl' sl hsl
    exact ⟨slw, h1, h2, h3, fun j => hid _ _ (h3 j)⟩) hbl

end DecMap

end Diagram.Typing
