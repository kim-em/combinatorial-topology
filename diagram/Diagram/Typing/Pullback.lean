module

public import Diagram.Typing.Degen

/-!
# Diagram.Typing.Pullback — restriction and pullback of valid maps

Dorn's `thm:restriction_of_collapse` (`anc.tex:1269`) in the dense setting, as a joint
induction over the levels (`PbBnd.zz`) in the style of `NbBnd`:

* good embeddings have non-empty image and are determined by their image (`goodZ_uniq`);
* the restriction of a valid diagram to a good embedding is valid (`PbBnd.RV`);
* the pullback of a valid map along a good embedding of its target is a valid map from the
  restriction of the source (to the pulled-back embedding) to the restriction of the target
  (`PbBnd.PV`);
* pullback is functorial: `pullback (f ≫ g) = pullback f ∘ pullback g` (`PbBnd.PF`).

Consequences: `nbhdValid` discharges `NbhdValid`, so `localTypedD_topDeg` holds
unconditionally (`localTypedD_topDeg'`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative Diagram.Internal

variable {L : Level} {P : PtOps L}

/-! ## Good embeddings are determined by their images -/

theorem fib_iff {ss : List Emb} {y : Nat} {a : List Height} :
    fib ss y a ↔ ∃ h : y < ss.length, inImg a ss[y] := by
  constructor
  · rintro ⟨e, he, ha⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp he
    exact ⟨h, ha⟩
  · rintro ⟨h, ha⟩
    exact ⟨_, List.getElem?_eq_getElem h, ha⟩

theorem inImg_win {x : Height} {a : List Height} {lo hi : Nat} {ss : List Emb} :
    inImg (x :: a) (.win lo hi ss) ↔ 2 * lo ≤ x.toNat ∧ fib ss (x.toNat - 2 * lo) a := Iff.rfl

/-- The height at an interleaved position. -/
def hOf (y : Nat) : Height := if y % 2 = 0 then .regular (y / 2) else .singular (y / 2)

theorem hOf_toNat (y : Nat) : (hOf y).toNat = y := by
  unfold hOf; split <;> simp [Height.toNat] <;> omega

/-- The fibres of a good window are good. -/
theorem goodZ_fib {X : Zigzag L} {lo hi : Nat} {ss : List Emb} (hg : goodZ P X (.win lo hi ss))
    (y : Nat) (hy : y < ss.length) :
    (∀ i, y = 2 * i → ∃ h : lo + i < X.len + 1, P.good (X.reg ⟨lo + i, h⟩) ss[y]) ∧
    (∀ j, y = 2 * j + 1 → ∃ h : lo + j < X.len, P.good (X.sing ⟨lo + j, h⟩) ss[y]) := by
  obtain ⟨hlh, hhi, hlen, hR, hS⟩ := hg
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · subst hi
    exact ⟨by omega, hR i _ (List.getElem?_eq_getElem hy) (by omega)⟩
  · subst hj
    exact ⟨by omega, (hS j _ (List.getElem?_eq_getElem hy) (by omega)).1⟩

section Uniq

variable (hne : ∀ X e, P.good X e → ∃ a, inImg a e)
include hne

theorem goodZ_fib_ne {X : Zigzag L} {lo hi : Nat} {ss : List Emb} (hg : goodZ P X (.win lo hi ss))
    (y : Nat) (hy : y < ss.length) : ∃ a, fib ss y a := by
  obtain ⟨i, rfl | rfl⟩ : ∃ i, y = 2 * i ∨ y = 2 * i + 1 := ⟨y / 2, by omega⟩
  · obtain ⟨_, h⟩ := (goodZ_fib hg _ hy).1 i rfl
    obtain ⟨a, ha⟩ := hne _ _ h
    exact ⟨a, fib_iff.2 ⟨hy, ha⟩⟩
  · obtain ⟨_, h⟩ := (goodZ_fib hg _ hy).2 i rfl
    obtain ⟨a, ha⟩ := hne _ _ h
    exact ⟨a, fib_iff.2 ⟨hy, ha⟩⟩

/-- Good embeddings have non-empty image, one level up. -/
theorem goodZ_ne {X : Zigzag L} {e : Emb} (hg : goodZ P X e) : ∃ a, inImg a e := by
  rcases e with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  obtain ⟨a, ha⟩ := goodZ_fib_ne hne hg 0 (by have := hg.2.2.1; omega)
  exact ⟨.regular lo :: a, inImg_win.2 ⟨by simp [Height.toNat], by simpa [Height.toNat] using ha⟩⟩

variable (huniq : ∀ X e e', P.good X e → P.good X e' → (∀ a, inImg a e ↔ inImg a e') → e = e')
include huniq

/-- **A good embedding is determined by its image**, one level up. -/
theorem goodZ_uniq {X : Zigzag L} {e e' : Emb} (hg : goodZ P X e) (hg' : goodZ P X e')
    (him : ∀ a, inImg a e ↔ inImg a e') : e = e' := by
  rcases e with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  rcases e' with _ | ⟨lo', hi', ss'⟩
  · exact hg'.elim
  have l1 := hg.2.2.1
  have l2 := hg'.2.2.1
  have hlh := hg.1
  have hlh' := hg'.1
  -- the windows start at the same height
  have hlo : lo = lo' := by
    obtain ⟨a, ha⟩ := goodZ_fib_ne hne hg 0 (by omega)
    obtain ⟨a', ha'⟩ := goodZ_fib_ne hne hg' 0 (by omega)
    have h1 := (him (.regular lo :: a)).1 (inImg_win.2 ⟨by simp [Height.toNat],
      by simpa [Height.toNat] using ha⟩)
    have h2 := (him (.regular lo' :: a')).2 (inImg_win.2 ⟨by simp [Height.toNat],
      by simpa [Height.toNat] using ha'⟩)
    simp only [inImg_win, Height.toNat] at h1 h2
    omega
  subst hlo
  -- the fibres have the same images
  have hfib : ∀ y a, fib ss y a ↔ fib ss' y a := by
    intro y a
    have := him (hOf (2 * lo + y) :: a)
    simp only [inImg_win, hOf_toNat, show 2 * lo + y - 2 * lo = y by omega, true_and,
      Nat.le_add_right] at this
    exact this
  have hlen : ss.length = ss'.length := by
    have k1 : ∀ y, y < ss.length → y < ss'.length := fun y hy => by
      obtain ⟨a, ha⟩ := goodZ_fib_ne hne hg y hy
      exact fib_lt ((hfib y a).1 ha)
    have k2 : ∀ y, y < ss'.length → y < ss.length := fun y hy => by
      obtain ⟨a, ha⟩ := goodZ_fib_ne hne hg' y hy
      exact fib_lt ((hfib y a).2 ha)
    have := k1 (ss.length - 1) (by omega)
    have := k2 (ss'.length - 1) (by omega)
    omega
  obtain rfl : hi = hi' := by omega
  congr 1
  apply List.ext_getElem hlen
  intro y hy hy'
  have himg : ∀ a, inImg a ss[y] ↔ inImg a ss'[y] := fun a => by
    have := hfib y a
    simp only [fib_iff, hy, hy', exists_true_left] at this
    exact this
  obtain ⟨i, rfl | rfl⟩ : ∃ i, y = 2 * i ∨ y = 2 * i + 1 := ⟨y / 2, by omega⟩
  · obtain ⟨h, g1⟩ := (goodZ_fib hg _ hy).1 i rfl
    obtain ⟨_, g2⟩ := (goodZ_fib hg' _ hy').1 i rfl
    exact huniq _ _ _ g1 g2 himg
  · obtain ⟨h, g1⟩ := (goodZ_fib hg _ hy).2 i rfl
    obtain ⟨_, g2⟩ := (goodZ_fib hg' _ hy').2 i rfl
    exact huniq _ _ _ g1 g2 himg

end Uniq

/-! ## What a pullback records -/

section Inv

variable (O : NbOps L)

theorem pullbackZ_inv {f : ZMap L} {lo hi : Nat} {ss : List Emb} {E' : Emb} {g : ZMap L}
    (h : pullbackZ O f (.win lo hi ss) = some (E', g)) :
    ∃ (hlo : lo < f.cod.len + 1) (hhi : hi < f.cod.len + 1) (D : List Emb),
      E' = .win (f.reg ⟨lo, hlo⟩).val (f.reg ⟨hi, hhi⟩).val D ∧
      restrictZ O f.dom E' = some g.dom ∧ restrictZ O f.cod (.win lo hi ss) = some g.cod ∧
      g.reg = regDual g.sing ∧
      (∀ j : Fin g.dom.len, ∃ (hp : (f.reg ⟨lo, hlo⟩).val + j.val < f.dom.len) (e₀ e₁ : Emb),
         (f.sing ⟨_, hp⟩).val = lo + (g.sing j).val ∧
         ss[2 * (g.sing j).val + 1]? = some e₀ ∧ D[2 * j.val + 1]? = some e₁ ∧
         O.pullback (f.singC ⟨_, hp⟩) e₀ = some (e₁, g.singC j)) ∧
      (∀ k : Fin (g.cod.len + 1), ∃ (hk : lo + k.val < f.cod.len + 1) (e₀ e₁ : Emb),
         ss[2 * k.val]? = some e₀ ∧ O.pullback (f.regC ⟨_, hk⟩) e₀ = some (e₁, g.regC k)) := by
  unfold pullbackZ at h
  dsimp only at h
  by_cases hg : hi < lo ∨ f.cod.len < hi ∨ ss.length ≠ 2 * (hi - lo) + 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hg)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hg)] at h
  have hlo : lo < f.cod.len + 1 := by omega
  have hhi : hi < f.cod.len + 1 := by omega
  simp only [hlo, hhi, dite_true, Option.bind_eq_bind, Option.bind_some] at h
  by_cases hw : (f.reg ⟨hi, hhi⟩).val < (f.reg ⟨lo, hlo⟩).val
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)] at h; cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hw)] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨SP, hSP, RE, hRE, RC, hRC, X', hX', Y', hY', h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hX'len, hY'len, hSPlen, hRClen, hmem⟩ := hc
    obtain ⟨-, gs⟩ := mapM_range_inv _ hSP
    obtain ⟨lRE, -⟩ := mapM_range_inv _ hRE
    obtain ⟨-, gr⟩ := mapM_range_inv _ hRC
    obtain ⟨-, -, hD1⟩ := interleave_spec RE SP _ lRE hSPlen
    refine ⟨hlo, hhi, _, rfl, hX', hY', rfl, fun j => ?_, fun k => ?_⟩
    · have hj : j.val < SP.length := by have := j.isLt; dsimp only at this; omega
      have e1 := gs j.val hj
      have hp : (f.reg ⟨lo, hlo⟩).val + j.val < f.dom.len := by
        by_contra hn; simp [hn] at e1
      simp only [hp, dite_true] at e1
      split at e1
      · cases e1
      rename_i hnt
      simp only [Option.bind_eq_some_iff, nthO] at e1
      obtain ⟨e₀, he₀, ⟨e₁, g₁⟩, hpb, hy⟩ := e1
      simp only [pure, Option.some.injEq] at hy
      refine ⟨hp, e₀, e₁, ?_, ?_, ?_, ?_⟩
      · simp only [List.get_eq_getElem, Fin.val_cast, ← hy]; omega
      · simp only [List.get_eq_getElem, Fin.val_cast, ← hy]; exact he₀
      · rw [hD1 j.val (by omega)]
        simp only [List.get_eq_getElem, Fin.val_cast, ← hy]
      · simp only [List.get_eq_getElem, Fin.val_cast, ← hy]; exact hpb
    · have hk : k.val < RC.length := by have := k.isLt; dsimp only at this; omega
      have e1 := gr k.val hk
      have hk' : lo + k.val < f.cod.len + 1 := by
        by_contra hn; simp [hn] at e1
      simp only [hk', dite_true, Option.bind_eq_some_iff, nthO] at e1
      obtain ⟨e₀, he₀, ⟨e₁, g₁⟩, hpb, hy⟩ := e1
      simp only [pure, Option.some.injEq] at hy
      refine ⟨hk', e₀, e₁, he₀, ?_⟩
      simp only [List.get_eq_getElem, Fin.val_cast, ← hy]; exact hpb
  · cases h

end Inv

/-! ## The bundle of facts, and restriction one level up -/

/-- The pullback facts of one level. -/
structure PbBnd (O : NbOps L) (P : PtOps L) : Prop where
  ne : ∀ X e, P.good X e → ∃ a, inImg a e
  uniq : ∀ X e e', P.good X e → P.good X e' → (∀ a, inImg a e ↔ inImg a e') → e = e'
  RV : ∀ X e N, L.ObjOK X → P.good X e → O.restrict X e = some N → L.ObjOK N
  PV : ∀ f e e' g, L.MorOK f → P.good (L.tgt f) e → O.pullback f e = some (e', g) →
    L.MorOK g ∧ O.restrict (L.src f) e' = some (L.src g) ∧ O.restrict (L.tgt f) e = some (L.tgt g)
  PF : ∀ A B e e₁ B' e₂ A', L.MorOK A → L.MorOK B → L.tgt A = L.src B → P.good (L.tgt B) e →
    O.pullback B e = some (e₁, B') → O.pullback A e₁ = some (e₂, A') →
    O.pullback (L.comp A B) e = some (e₂, L.comp A' B')

section Restrict

variable {O : NbOps L} (hN : NbBnd O P)
  (huniq : ∀ X e e', P.good X e → P.good X e' → (∀ a, inImg a e ↔ inImg a e') → e = e')
include hN huniq

/-- What a restriction to a good window records: the restricted legs are the pullbacks of
the legs, along the singular fibre, to the adjacent regular fibres. -/
theorem restrictZ_sem {X : Zigzag L} (hX : X.OK) {lo hi : Nat} {ss : List Emb} {N : Zigzag L}
    (hg : goodZ P X (.win lo hi ss)) (h : restrictZ O X (.win lo hi ss) = some N) :
    N.len = hi - lo ∧
    (∀ i (hi' : i < N.len + 1), ∃ (hx : lo + i < X.len + 1) (e : Emb), ss[2 * i]? = some e ∧
        O.restrict (X.reg ⟨lo + i, hx⟩) e = some (N.reg ⟨i, hi'⟩)) ∧
    (∀ j (hj : j < N.len), ∃ (hx : lo + j < X.len) (e e₀ e₁ : Emb), ss[2 * j + 1]? = some e ∧
        ss[2 * j]? = some e₀ ∧ ss[2 * j + 2]? = some e₁ ∧
        O.restrict (X.sing ⟨lo + j, hx⟩) e = some (N.sing ⟨j, hj⟩) ∧
        O.pullback (X.fwd ⟨lo + j, hx⟩) e = some (e₀, N.fwd ⟨j, hj⟩) ∧
        O.pullback (X.bwd ⟨lo + j, hx⟩) e = some (e₁, N.bwd ⟨j, hj⟩)) := by
  obtain ⟨hlh, hhi, hlen, hN', hR, hS⟩ := restrictZ_spec O h
  refine ⟨hN', hR, fun j hj => ?_⟩
  obtain ⟨hx, e, he, hr, ⟨eA, hA⟩, ⟨eB, hB⟩⟩ := hS j hj
  obtain ⟨hgood, hF, hBw⟩ := hg.2.2.2.2 j e he hx
  have g0 : ∀ y, y < ss.length → ∃ e, ss[y]? = some e := fun y hy =>
    ⟨ss[y], List.getElem?_eq_getElem hy⟩
  obtain ⟨e₀, he₀⟩ := g0 (2 * j) (by omega)
  obtain ⟨e₁, he₁⟩ := g0 (2 * j + 2) (by omega)
  have hg₀ : P.good (X.reg ⟨lo + j, by omega⟩) e₀ := hg.2.2.2.1 j e₀ he₀ (by omega)
  have hg₁ : P.good (X.reg ⟨lo + (j + 1), by omega⟩) e₁ :=
    hg.2.2.2.1 (j + 1) e₁ (by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact he₁) (by omega)
  obtain ⟨eA', gA, hA', hgA, himA⟩ := hN.PB _ e (hX.fwd_ok ⟨lo + j, hx⟩)
    (by rw [hX.fwd_tgt]; exact hgood)
  obtain ⟨eB', gB, hB', hgB, himB⟩ := hN.PB _ e (hX.bwd_ok ⟨lo + j, hx⟩)
    (by rw [hX.bwd_tgt]; exact hgood)
  rw [hA] at hA'
  rw [hB] at hB'
  simp only [Option.some.injEq, Prod.mk.injEq] at hA' hB'
  obtain ⟨rfl, rfl⟩ := hA'
  obtain ⟨rfl, rfl⟩ := hB'
  rw [hX.fwd_src] at hgA
  rw [hX.bwd_src] at hgB
  have eA0 : eA = e₀ := huniq _ _ _ hgA hg₀ (fun a => by rw [himA a, hF e₀ he₀ a])
  have eB1 : eB = e₁ := by
    refine huniq _ _ _ hgB ?_ (fun a => by rw [himB a, hBw e₁ he₁ a])
    have : Fin.succ (⟨lo + j, hx⟩ : Fin X.len) = ⟨lo + (j + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [this]; exact hg₁
  subst eA0 eB1
  exact ⟨hx, e, eA, eB, he, he₀, he₁, hr, hA, hB⟩

/-- **The restriction of a valid zigzag to a good embedding is valid**, one level up. -/
theorem restrictZ_ok
    (hRV : ∀ X e N, L.ObjOK X → P.good X e → O.restrict X e = some N → L.ObjOK N)
    (hPV : ∀ f e e' g, L.MorOK f → P.good (L.tgt f) e → O.pullback f e = some (e', g) →
      L.MorOK g ∧ O.restrict (L.src f) e' = some (L.src g) ∧
        O.restrict (L.tgt f) e = some (L.tgt g))
    {X : Zigzag L} (hX : X.OK) {E : Emb} (hg : goodZ P X E) {N : Zigzag L}
    (h : restrictZ O X E = some N) : N.OK := by
  rcases E with _ | ⟨lo, hi, ss⟩
  · exact hg.elim
  obtain ⟨hlen, hR, hS⟩ := restrictZ_sem hN huniq hX hg h
  have hgR := hg.2.2.2.1
  have hgS := hg.2.2.2.2
  -- the legs at singular height `j`
  have leg : ∀ j : Fin N.len, L.MorOK (N.fwd j) ∧ L.MorOK (N.bwd j) ∧
      L.src (N.fwd j) = N.reg j.castSucc ∧ L.tgt (N.fwd j) = N.sing j ∧
      L.src (N.bwd j) = N.reg j.succ ∧ L.tgt (N.bwd j) = N.sing j := by
    intro j
    obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, hr, hA, hB⟩ := hS j.val j.isLt
    have hgood := (hgS j.val e he hx).1
    obtain ⟨hA1, hA2, hA3⟩ := hPV _ _ _ _ (hX.fwd_ok _) (by rw [hX.fwd_tgt]; exact hgood) hA
    obtain ⟨hB1, hB2, hB3⟩ := hPV _ _ _ _ (hX.bwd_ok _) (by rw [hX.bwd_tgt]; exact hgood) hB
    obtain ⟨_, e₀', he₀', hr₀⟩ := hR j.val (by omega)
    obtain ⟨_, e₁', he₁', hr₁⟩ := hR (j.val + 1) (by omega)
    rw [he₀] at he₀'; cases he₀'
    rw [show 2 * (j.val + 1) = 2 * j.val + 2 by omega, he₁] at he₁'; cases he₁'
    rw [hX.fwd_src] at hA2
    rw [hX.bwd_src] at hB2
    rw [hX.fwd_tgt] at hA3
    rw [hX.bwd_tgt] at hB3
    refine ⟨hA1, hB1, ?_, ?_, ?_, ?_⟩
    · have : Fin.castSucc (⟨lo + j.val, hx⟩ : Fin X.len) = ⟨lo + j.val, by omega⟩ := rfl
      rw [this, hr₀] at hA2
      exact (Option.some.inj hA2).symm
    · rw [hr] at hA3; exact (Option.some.inj hA3).symm
    · have : Fin.succ (⟨lo + j.val, hx⟩ : Fin X.len) = ⟨lo + (j.val + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, hr₁] at hB2
      exact (Option.some.inj hB2).symm
    · rw [hr] at hB3; exact (Option.some.inj hB3).symm
  refine ⟨fun i => ?_, fun j => ?_, fun j => (leg j).1, fun j => (leg j).2.1,
    fun j => (leg j).2.2.1, fun j => (leg j).2.2.2.1, fun j => (leg j).2.2.2.2.1,
    fun j => (leg j).2.2.2.2.2⟩
  · obtain ⟨hx, e, he, hr⟩ := hR i.val i.isLt
    exact hRV _ _ _ (hX.reg_ok _) (hgR i.val e he hx) hr
  · obtain ⟨hx, e, -, -, he, -, -, hr, -⟩ := hS j.val j.isLt
    exact hRV _ _ _ (hX.sing_ok _) (hgS j.val e he hx).1 hr

end Restrict

/-! ## What a pullback along a valid map records -/

section PbSem

variable {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P)
  (huniq : ∀ X e e', P.good X e → P.good X e' → (∀ a, inImg a e ↔ inImg a e') → e = e')
include hP hN huniq

theorem pullbackZ_sem {f : ZMap L} (hf : f.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P f.cod (.win lo hi ss)) {E' : Emb} {g : ZMap L}
    (h : pullbackZ O f (.win lo hi ss) = some (E', g)) :
    ∃ (hlo : lo < f.cod.len + 1) (hhi : hi < f.cod.len + 1) (D : List Emb),
      E' = .win (f.reg ⟨lo, hlo⟩).val (f.reg ⟨hi, hhi⟩).val D ∧
      goodZ P f.dom E' ∧ (∀ a, inImg a E' ↔ Pre (relZ P f) (inImg · (.win lo hi ss)) a) ∧
      restrictZ O f.dom E' = some g.dom ∧ restrictZ O f.cod (.win lo hi ss) = some g.cod ∧
      g.dom.len = (f.reg ⟨hi, hhi⟩).val - (f.reg ⟨lo, hlo⟩).val ∧ g.cod.len = hi - lo ∧
      g.reg = regDual g.sing ∧ Monotone g.sing ∧
      (∀ j : Fin g.dom.len, ∃ (hp : (f.reg ⟨lo, hlo⟩).val + j.val < f.dom.len) (e₀ e₁ : Emb),
         (f.sing ⟨_, hp⟩).val = lo + (g.sing j).val ∧
         ss[2 * (g.sing j).val + 1]? = some e₀ ∧ D[2 * j.val + 1]? = some e₁ ∧
         O.pullback (f.singC ⟨_, hp⟩) e₀ = some (e₁, g.singC j)) ∧
      (∀ k : Fin (g.cod.len + 1), ∃ (hk : lo + k.val < f.cod.len + 1) (e₀ e₁ : Emb),
         (f.reg ⟨_, hk⟩).val = (f.reg ⟨lo, hlo⟩).val + (g.reg k).val ∧
         ss[2 * k.val]? = some e₀ ∧ D[2 * (g.reg k).val]? = some e₁ ∧
         O.pullback (f.regC ⟨_, hk⟩) e₀ = some (e₁, g.regC k)) := by
  obtain ⟨r, hr, hgood, himg⟩ := pullbackZ_spec hP hN hf hg
  rw [h, Option.some.injEq] at hr
  subst hr
  obtain ⟨hlo, hhi, D, hE, hX', hY', hreg, hS, hR⟩ := pullbackZ_inv O h
  subst hE
  dsimp only at hgood himg
  obtain ⟨hlh, -, hDlen, hdN, -, -⟩ := restrictZ_spec O hX'
  obtain ⟨-, -, -, hcN, -, -⟩ := restrictZ_spec O hY'
  have hlh' := hg.1
  refine ⟨hlo, hhi, D, ?_⟩
  generalize hlo' : (f.reg ⟨lo, hlo⟩).val = lo' at *
  generalize hhi' : (f.reg ⟨hi, hhi⟩).val = hi' at *
  have hmono : Monotone g.sing := by
    intro j j' hjj
    obtain ⟨hp, -, -, h1, -⟩ := hS j
    obtain ⟨hp', -, -, h1', -⟩ := hS j'
    have := hf.mono (show (⟨lo' + j.val, hp⟩ : Fin f.dom.len) ≤ ⟨lo' + j'.val, hp'⟩ from
      Fin.mk_le_mk.mpr (by have : j.val ≤ j'.val := hjj; omega))
    have : (f.sing ⟨lo' + j.val, hp⟩).val ≤ (f.sing ⟨lo' + j'.val, hp'⟩).val := this
    change (g.sing j).val ≤ (g.sing j').val
    omega
  refine ⟨rfl, hgood, himg, hX', hY', hdN, hcN, hreg, hmono, hS, fun k => ?_⟩
  obtain ⟨hk, e₀, e₁, he₀, hpb⟩ := hR k
  have hkc : k.val ≤ hi - lo := by have := k.isLt; omega
  -- the regular map of the pullback
  have hm1 := reg_mono hf (i := ⟨lo, hlo⟩) (i' := ⟨lo + k.val, hk⟩) (Fin.mk_le_mk.mpr (by omega))
  have hm2 := reg_mono hf (i := ⟨lo + k.val, hk⟩) (i' := ⟨hi, hhi⟩) (Fin.mk_le_mk.mpr (by omega))
  rw [hlo'] at hm1
  rw [hhi'] at hm2
  have hrk : (g.reg k).val = (f.reg ⟨lo + k.val, hk⟩).val - lo' := by
    rw [hreg]
    refine (regDual_eq_iff hmono k _ (by omega)).2 fun j => ?_
    obtain ⟨hp, -, -, h1, -⟩ := hS j
    have := lt_reg_iff hf ⟨lo' + j.val, hp⟩ ⟨lo + k.val, hk⟩
    simp only at this
    omega
  refine ⟨hk, e₀, e₁, by omega, he₀, ?_, hpb⟩
  -- the fibre of the pulled-back window is the pullback along `regC`
  have hy : 2 * (g.reg k).val < D.length := by omega
  refine (List.getElem?_eq_getElem hy).trans (congrArg some ?_)
  obtain ⟨-, -, -, hgR, -⟩ := hgood
  have g1 := hgR (g.reg k).val _ (List.getElem?_eq_getElem hy) (by omega)
  obtain ⟨e₁', g₁', hpb', hg₁', him₁'⟩ := hN.PB _ e₀ (hf.regC_ok ⟨lo + k.val, hk⟩)
    (by rw [hf.regC_tgt]; exact hg.2.2.2.1 k.val e₀ he₀ hk)
  rw [hpb, Option.some.injEq, Prod.mk.injEq] at hpb'
  obtain ⟨rfl, rfl⟩ := hpb'
  rw [hf.regC_src] at hg₁'
  have e3 : f.reg ⟨lo + k.val, hk⟩ = ⟨lo' + (g.reg k).val, by omega⟩ := Fin.ext (by simp; omega)
  rw [e3] at hg₁'
  refine huniq _ _ _ g1 hg₁' (fun a => ?_)
  rw [him₁' a]
  have := himg (.regular (lo' + (g.reg k).val) :: a)
  have hle : 2 * lo' ≤ 2 * (lo' + (g.reg k).val) := by omega
  simp only [inImg_win, Height.toNat, hle, show 2 * (lo' + (g.reg k).val) - 2 * lo' = 2 * (g.reg k).val
    by omega, true_and, fib_iff, hy, exists_true_left] at this
  rw [this, ← contrib_rr hP hf hg (lo + k.val) hk (by omega) (by omega) (by omega) a,
    show 2 * (lo + k.val) - 2 * lo = 2 * k.val by omega]
  exact Pre_congr (fun c => (fib_of_eq he₀ c)) a

end PbSem

/-! ## The pullback of a valid map is valid -/

section PbOK

variable {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P)
include hP hN hB

omit hP hN in
/-- Pullbacks of two factorisations of one map along one embedding give one composite. -/
theorem PbBnd.sq {A B A' B' : L.Mor} {e eB eB' eA eA' : Emb} {u v u' v' : L.Mor}
    (hA : L.MorOK A) (hB' : L.MorOK B) (hA' : L.MorOK A') (hB'' : L.MorOK B')
    (h1 : L.tgt A = L.src B) (h2 : L.tgt A' = L.src B') (g1 : P.good (L.tgt B) e)
    (g2 : P.good (L.tgt B') e) (p1 : O.pullback B e = some (eB, v))
    (p2 : O.pullback A eB = some (eA, u)) (p3 : O.pullback B' e = some (eB', v'))
    (p4 : O.pullback A' eB' = some (eA', u')) (hc : L.comp A B = L.comp A' B') :
    L.comp u v = L.comp u' v' := by
  have k1 := hB.PF A B e eB v eA u hA hB' h1 g1 p1 p2
  have k2 := hB.PF A' B' e eB' v' eA' u' hA' hB'' h2 g2 p3 p4
  rw [hc, k2, Option.some.injEq, Prod.mk.injEq] at k1
  exact k1.2.symm

/-- **The pullback of a valid zigzag map along a good window is valid**, from the restriction
of the domain to the pulled-back window to the restriction of the codomain. -/
theorem pullbackZ_ok {f : ZMap L} (hf : f.OK) {lo hi : Nat} {ss : List Emb}
    (hg : goodZ P f.cod (.win lo hi ss)) {E' : Emb} {g : ZMap L}
    (h : pullbackZ O f (.win lo hi ss) = some (E', g)) :
    g.OK ∧ restrictZ O f.dom E' = some g.dom ∧ restrictZ O f.cod (.win lo hi ss) = some g.cod := by
  obtain ⟨hlo, hhi, D, hE, hgE, -, hX', hY', hdN, hcN, hreg, hmono, hS, hR⟩ :=
    pullbackZ_sem hP hN hB.uniq hf hg h
  refine ⟨?_, hX', hY'⟩
  subst hE
  have hdom := restrictZ_ok hN hB.uniq hB.RV hB.PV hf.dom_ok hgE hX'
  have hcod := restrictZ_ok hN hB.uniq hB.RV hB.PV hf.cod_ok hg hY'
  obtain ⟨-, dR, dS⟩ := restrictZ_sem hN hB.uniq hf.dom_ok hgE hX'
  obtain ⟨-, cR, cS⟩ := restrictZ_sem hN hB.uniq hf.cod_ok hg hY'
  have hlh := hg.1
  generalize (f.reg ⟨lo, hlo⟩).val = lo' at *
  generalize (f.reg ⟨hi, hhi⟩).val = hi' at *
  -- goodness of the fibres, transported along index equalities
  have gS : ∀ t e, ss[2 * t + 1]? = some e → ∀ x : Fin f.cod.len, x.val = lo + t →
      P.good (f.cod.sing x) e := by
    intro t e he x hx
    have hxe : x = ⟨lo + t, by have := x.isLt; omega⟩ := Fin.ext hx
    rw [hxe]; exact (hg.2.2.2.2 t e he _).1
  have gR : ∀ k e, ss[2 * k]? = some e → ∀ x : Fin (f.cod.len + 1), x.val = lo + k →
      P.good (f.cod.reg x) e := by
    intro k e he x hx
    have hxe : x = ⟨lo + k, by have := x.isLt; omega⟩ := Fin.ext hx
    rw [hxe]; exact hg.2.2.2.1 k e he _
  -- the components
  have cs : ∀ j : Fin g.dom.len, L.MorOK (g.singC j) ∧ L.src (g.singC j) = g.dom.sing j ∧
      L.tgt (g.singC j) = g.cod.sing (g.sing j) := by
    intro j
    obtain ⟨hp, e₀, e₁, h1, he₀, he₁, hpb⟩ := hS j
    have hgood : P.good (L.tgt (f.singC ⟨lo' + j.val, hp⟩)) e₀ := by
      rw [hf.singC_tgt]; exact gS _ e₀ he₀ _ h1
    obtain ⟨k1, k2, k3⟩ := hB.PV _ _ _ _ (hf.singC_ok _) hgood hpb
    obtain ⟨_, e, -, -, he, -, -, hr, -⟩ := dS j.val j.isLt
    rw [he₁] at he; cases he
    obtain ⟨_, e', -, -, he', -, -, hr', -⟩ := cS (g.sing j).val (g.sing j).isLt
    rw [he₀] at he'; cases he'
    rw [hf.singC_src, hr] at k2
    rw [hf.singC_tgt, show f.sing ⟨lo' + j.val, hp⟩ = ⟨lo + (g.sing j).val, by omega⟩ from
      Fin.ext h1, hr'] at k3
    exact ⟨k1, (Option.some.inj k2).symm, (Option.some.inj k3).symm⟩
  have cr : ∀ k : Fin (g.cod.len + 1), L.MorOK (g.regC k) ∧
      L.src (g.regC k) = g.dom.reg (g.reg k) ∧ L.tgt (g.regC k) = g.cod.reg k := by
    intro k
    obtain ⟨hk, e₀, e₁, h1, he₀, he₁, hpb⟩ := hR k
    have hgood : P.good (L.tgt (f.regC ⟨lo + k.val, hk⟩)) e₀ := by
      rw [hf.regC_tgt]; exact gR _ e₀ he₀ _ rfl
    obtain ⟨k1, k2, k3⟩ := hB.PV _ _ _ _ (hf.regC_ok _) hgood hpb
    obtain ⟨_, e, he, hr⟩ := dR (g.reg k).val (g.reg k).isLt
    rw [he₁] at he; cases he
    obtain ⟨_, e', he', hr'⟩ := cR k.val k.isLt
    rw [he₀] at he'; cases he'
    rw [hf.regC_src, show f.reg ⟨lo + k.val, hk⟩ = ⟨lo' + (g.reg k).val, by omega⟩ from
      Fin.ext h1, hr] at k2
    rw [hf.regC_tgt, hr'] at k3
    exact ⟨k1, (Option.some.inj k2).symm, (Option.some.inj k3).symm⟩
  -- the commuting squares, pulled back
  have hreg' : ∀ k : Fin (g.cod.len + 1), ∀ hk : lo + k.val < f.cod.len + 1,
      (f.reg ⟨lo + k.val, hk⟩).val = lo' + (g.reg k).val := fun k hk => by
    obtain ⟨hk', -, -, h1, -⟩ := hR k; exact h1
  refine ⟨hdom, hcod, hmono, hreg, fun j => (cs j).1, fun k => (cr k).1, fun j => (cs j).2.1,
    fun j => (cs j).2.2, fun k => (cr k).2.1, fun k => (cr k).2.2, ?_, ?_, ?_, ?_⟩
  · -- left
    intro i j hij hji
    obtain ⟨hp, e₀, e₁, h1, he₀, he₁, hpb⟩ := hS j
    obtain ⟨_, e, d₀, -, he, hd₀, -, -, hfw, -⟩ := dS j.val j.isLt
    rw [he₁] at he; cases he
    obtain ⟨hx, c, c₀, -, hc, hc₀, -, -, hcf, -⟩ := cS i.val i.isLt
    obtain ⟨hk, r₀, r₁, hr1, hr₀, -, hrpb⟩ := hR i.castSucc
    rw [hji] at h1 he₀
    rw [he₀] at hc; cases hc
    simp only [Fin.val_castSucc] at hr₀ hr1 hrpb
    rw [hr₀] at hc₀; cases hc₀
    have hj' : (g.reg i.castSucc).val = j.val := by rw [hij]; rfl
    have sqf := hf.left ⟨lo + i.val, hx⟩ ⟨lo' + j.val, hp⟩ (Fin.ext (by simp; omega)) (Fin.ext h1)
    exact hB.sq (hf.dom_ok.fwd_ok _) (hf.singC_ok _) (hf.regC_ok _) (hf.cod_ok.fwd_ok _)
      (by rw [hf.dom_ok.fwd_tgt, hf.singC_src]) (by rw [hf.regC_tgt, hf.cod_ok.fwd_src]; rfl)
      (by rw [hf.singC_tgt]; exact gS _ _ he₀ _ h1) (by rw [hf.cod_ok.fwd_tgt]; exact gS _ _ he₀ _ rfl)
      hpb hfw hcf hrpb sqf
  · -- right
    intro i j hij hji
    obtain ⟨hp, e₀, e₁, h1, he₀, he₁, hpb⟩ := hS j
    obtain ⟨_, e, -, d₁, he, -, hd₁, -, -, hbw⟩ := dS j.val j.isLt
    rw [he₁] at he; cases he
    obtain ⟨hx, c, -, c₁, hc, -, hc₁, -, -, hcb⟩ := cS i.val i.isLt
    obtain ⟨hk, r₀, r₁, hr1, hr₀, -, hrpb⟩ := hR i.succ
    rw [hji] at h1 he₀
    rw [he₀] at hc; cases hc
    simp only [Fin.val_succ] at hr₀ hr1 hrpb
    rw [show 2 * (i.val + 1) = 2 * i.val + 2 by omega, hc₁] at hr₀; cases hr₀
    have hj' : (g.reg i.succ).val = j.val + 1 := by rw [hij]; rfl
    have e5 : (⟨lo + (i.val + 1), hk⟩ : Fin (f.cod.len + 1)) = Fin.succ ⟨lo + i.val, hx⟩ :=
      Fin.ext (by simp; omega)
    rw [e5] at hrpb hr1
    have sqf := hf.right ⟨lo + i.val, hx⟩ ⟨lo' + j.val, hp⟩
      (Fin.ext (show (f.reg _).val = lo' + j.val + 1 by rw [hr1]; omega)) (Fin.ext h1)
    exact hB.sq (hf.dom_ok.bwd_ok _) (hf.singC_ok _) (hf.regC_ok _) (hf.cod_ok.bwd_ok _)
      (by rw [hf.dom_ok.bwd_tgt, hf.singC_src])
      (by rw [hf.regC_tgt, hf.cod_ok.bwd_src])
      (by rw [hf.singC_tgt]; exact gS _ _ he₀ _ h1) (by rw [hf.cod_ok.bwd_tgt]; exact gS _ _ he₀ _ rfl)
      hpb hbw hcb hrpb sqf
  · -- inner
    intro j j' hjj hs
    obtain ⟨hp, e₀, e₁, h1, he₀, he₁, hpb⟩ := hS j
    obtain ⟨hp', e₀', e₁', h1', he₀', he₁', hpb'⟩ := hS j'
    rw [← hs] at he₀' h1'
    rw [he₀] at he₀'; cases he₀'
    obtain ⟨_, e, -, d₁, he, -, hd₁, -, -, hbw⟩ := dS j.val j.isLt
    rw [he₁] at he; cases he
    obtain ⟨_, e', d₀', -, he', hd₀', -, -, hfw', -⟩ := dS j'.val j'.isLt
    rw [he₁'] at he'; cases he'
    have sqf := hf.inner ⟨lo' + j.val, hp⟩ ⟨lo' + j'.val, hp'⟩ (by simp; omega)
      (Fin.ext (by rw [h1, h1']))
    exact hB.sq (hf.dom_ok.bwd_ok _) (hf.singC_ok _) (hf.dom_ok.fwd_ok _) (hf.singC_ok _)
      (by rw [hf.dom_ok.bwd_tgt, hf.singC_src]) (by rw [hf.dom_ok.fwd_tgt, hf.singC_src])
      (by rw [hf.singC_tgt]; exact gS _ _ he₀ _ h1) (by rw [hf.singC_tgt]; exact gS _ _ he₀ _ h1')
      hpb hbw hpb' hfw' sqf
  · -- empty
    intro i hei
    obtain ⟨hx, c, c₀, c₁, hc, hc₀, hc₁, -, hcf, hcb⟩ := cS i.val i.isLt
    obtain ⟨hk, r₀, r₁, hr1, hr₀, -, hrpb⟩ := hR i.castSucc
    obtain ⟨hk', s₀, s₁, hs1, hs₀, -, hspb⟩ := hR i.succ
    simp only [Fin.val_castSucc] at hr₀ hr1 hrpb
    simp only [Fin.val_succ] at hs₀ hs1 hspb
    rw [hr₀] at hc₀; cases hc₀
    rw [show 2 * (i.val + 1) = 2 * i.val + 2 by omega, hc₁] at hs₀; cases hs₀
    have e5 : (⟨lo + (i.val + 1), hk'⟩ : Fin (f.cod.len + 1)) = Fin.succ ⟨lo + i.val, hx⟩ :=
      Fin.ext (by simp; omega)
    rw [e5] at hspb hs1
    have sqf := hf.empty ⟨lo + i.val, hx⟩ (Fin.ext (by
      rw [show Fin.castSucc (⟨lo + i.val, hx⟩ : Fin f.cod.len) = ⟨lo + i.val, hk⟩ from rfl, hr1,
        hs1, hei]))
    exact hB.sq (hf.regC_ok _) (hf.cod_ok.fwd_ok _) (hf.regC_ok _) (hf.cod_ok.bwd_ok _)
      (by rw [hf.regC_tgt, hf.cod_ok.fwd_src]; rfl) (by rw [hf.regC_tgt, hf.cod_ok.bwd_src])
      (by rw [hf.cod_ok.fwd_tgt]; exact gS _ _ hc _ rfl)
      (by rw [hf.cod_ok.bwd_tgt]; exact gS _ _ hc _ rfl) hcf hrpb hcb hspb sqf

end PbOK

/-! ## Pullback is functorial -/

/-- Extensionality for maps whose regular map is the dual of the singular map. -/
theorem zmap_ext_dual {f g : ZMap L} (hd : f.dom = g.dom) (hc : f.cod = g.cod)
    (hs : ∀ j, (f.sing j).val = (g.sing (Fin.cast (by rw [hd]) j)).val)
    (hsc : ∀ j, f.singC j = g.singC (Fin.cast (by rw [hd]) j))
    (hf : f.reg = regDual f.sing) (hg : g.reg = regDual g.sing)
    (hrc : ∀ i, f.regC i = g.regC (Fin.cast (by rw [hc]) i)) : f = g := by
  obtain ⟨d, c, s, r, sc, rc⟩ := f
  obtain ⟨d', c', s', r', sc', rc'⟩ := g
  simp only at hd hc
  subst hd hc
  have : s = s' := funext fun j => Fin.ext (by simpa using hs j)
  subst this
  simp only at hf hg
  subst hf hg
  have h1 : sc = sc' := funext fun j => by simpa using hsc j
  have h2 : rc = rc' := funext fun j => by simpa using hrc j
  subst h1 h2
  rfl

section PbComp

variable {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P) (hL : Lawful L)
include hP hN hB hL

/-- **Pullback is functorial**, one level up: pulling back along `A ≫ B` is pulling back
along `B` and then along `A`, and the restricted map is the composite. -/
theorem pullbackZ_comp {A B : ZMap L} (hA : A.OK) (hBo : B.OK) (hAB : A.cod = B.dom)
    {lo hi : Nat} {ss : List Emb} (hg : goodZ P B.cod (.win lo hi ss)) {e₁ e₂ : Emb}
    {A' B' : ZMap L} (h1 : pullbackZ O B (.win lo hi ss) = some (e₁, B'))
    (h2 : pullbackZ O A e₁ = some (e₂, A')) :
    pullbackZ O (ZMap.comp A B) (.win lo hi ss) = some (e₂, ZMap.comp A' B') := by
  have hlen : A.cod.len = B.dom.len := by rw [hAB]
  have hABo : (ZMap.comp A B).OK := hL.zz.comp_ok A B hA hBo hAB
  rw [comp_eq A B hlen] at hABo ⊢
  obtain ⟨r, hr, hgr, himr⟩ := pullbackZ_spec hP hN hABo hg
  obtain ⟨hlo, hhi, D₁, hE₁, hgE₁, himE₁, hX₁, hY₁, -, -, hreg₁, -, hS₁, hR₁⟩ :=
    pullbackZ_sem hP hN hB.uniq hBo hg h1
  subst hE₁
  have hg₁ : goodZ P A.cod (.win (B.reg ⟨lo, hlo⟩).val (B.reg ⟨hi, hhi⟩).val D₁) := by rw [hAB]; exact hgE₁
  obtain ⟨hlo₁, hhi₁, D₂, hE₂, hgE₂, himE₂, hX₂, hY₂, -, -, hreg₂, -, hS₂, hR₂⟩ :=
    pullbackZ_sem hP hN hB.uniq hA hg₁ h2
  -- the pulled-back embeddings agree
  have hE : r.1 = e₂ := by
    refine goodZ_uniq hB.ne hB.uniq hgr hgE₂ (fun a => ?_)
    rw [himr a, himE₂ a]
    simp only [Pre, relZ_comp hP hA hBo hAB hlen, himE₁]
    constructor
    · rintro ⟨c, hc, b, k1, k2⟩; exact ⟨b, ⟨c, hc, k2⟩, k1⟩
    · rintro ⟨b, ⟨c, hc, k2⟩, k1⟩; exact ⟨c, hc, b, k1, k2⟩
  obtain ⟨E, g⟩ := r
  simp only at hE
  subst hE
  rw [hr]
  -- the restricted maps are composable
  have hAB' : A'.cod = B'.dom := by
    rw [hAB] at hY₂; rw [hY₂] at hX₁; exact Option.some.inj hX₁
  have hlen' : A'.cod.len = B'.dom.len := by rw [hAB']
  rw [comp_eq A' B' hlen']
  obtain ⟨hlo₃, hhi₃, D₃, hE₃, -, -, hX₃, hY₃, -, -, hreg₃, -, hS₃, hR₃⟩ :=
    pullbackZ_sem hP hN hB.uniq hABo hg hr
  subst hE₂
  simp only [Emb.win.injEq] at hE₃
  obtain ⟨-, -, rfl⟩ := hE₃
  have hA'o := (pullbackZ_ok hP hN hB hA hg₁ h2).1
  have hB'o := (pullbackZ_ok hP hN hB hBo hg h1).1
  have hC : (ZMap.comp A' B').OK := hL.zz.comp_ok A' B' hA'o hB'o hAB'
  rw [comp_eq A' B' hlen'] at hC
  have hd : g.dom = A'.dom := Option.some.inj (hX₃.symm.trans hX₂)
  have hc : g.cod = B'.cod := Option.some.inj (hY₃.symm.trans hY₁)
  rw [Option.some.injEq, Prod.mk.injEq]
  refine ⟨rfl, zmap_ext_dual hd hc (fun j => ?_) (fun j => ?_) hreg₃ hC.reg_eq (fun k => ?_)⟩
  · have hd' : g.dom.len = A'.dom.len := by rw [hd]
    obtain ⟨hp, s₀, s₁, k1, -, -, -⟩ := hS₃ j
    obtain ⟨hp₂, a₀, a₁, k2, -, -, -⟩ := hS₂ (Fin.cast hd' j)
    obtain ⟨hp₁, b₀, b₁, k3, -, -, -⟩ := hS₁ (Fin.cast hlen' (A'.sing (Fin.cast hd' j)))
    dsimp only [Fin.val_cast] at k2 k3 hp₁
    have q2 : Fin.cast hlen (A.sing ⟨_, hp⟩) = ⟨_, hp₁⟩ := Fin.ext (by
      rw [Fin.val_cast]; exact k2)
    change (B.sing (Fin.cast hlen (A.sing ⟨_, hp⟩))).val = lo + _ at k1
    rw [q2] at k1
    show _ = (B'.sing (Fin.cast hlen' (A'.sing (Fin.cast _ j)))).val
    omega
  · have hd' : g.dom.len = A'.dom.len := by rw [hd]
    obtain ⟨hp, s₀, s₁, k1, ks₀, -, kpb⟩ := hS₃ j
    obtain ⟨hp₂, a₀, a₁, k2, ka₀, -, kpb₂⟩ := hS₂ (Fin.cast hd' j)
    obtain ⟨hp₁, b₀, b₁, k3, kb₀, kb₁, kpb₁⟩ := hS₁ (Fin.cast hlen' (A'.sing (Fin.cast hd' j)))
    dsimp only [Fin.val_cast] at k2 k3 hp₁ kb₁ kb₀
    rw [ka₀] at kb₁; cases kb₁
    have q2 : Fin.cast hlen (A.sing ⟨_, hp⟩) = ⟨_, hp₁⟩ := Fin.ext (by
      rw [Fin.val_cast]; exact k2)
    change (B.sing (Fin.cast hlen (A.sing ⟨_, hp⟩))).val = lo + _ at k1
    change O.pullback (L.comp (A.singC ⟨_, hp⟩) (B.singC (Fin.cast hlen (A.sing ⟨_, hp⟩)))) s₀ =
      some (s₁, g.singC j) at kpb
    rw [q2] at k1 kpb
    rw [show (g.sing j).val = (B'.sing (Fin.cast hlen' (A'.sing (Fin.cast hd' j)))).val by omega,
      kb₀] at ks₀
    cases ks₀
    have pf := hB.PF _ _ _ _ _ _ _ (hA.singC_ok ⟨_, hp₂⟩) (hBo.singC_ok ⟨_, hp₁⟩)
      (by rw [hA.singC_tgt, hBo.singC_src, show A.sing ⟨_, hp₂⟩ = ⟨_, by omega⟩ from Fin.ext k2]
          exact zz_sing_eq hAB _ _ _)
      (by rw [hBo.singC_tgt, show B.sing ⟨_, hp₁⟩ = ⟨_, by omega⟩ from Fin.ext k3]
          exact (hg.2.2.2.2 _ _ kb₀ _).1) kpb₁ kpb₂
    exact (Prod.mk.inj (Option.some.inj (kpb.symm.trans pf))).2
  · have hc' : g.cod.len = B'.cod.len := by rw [hc]
    obtain ⟨hk, s₀, s₁, k1, ks₀, -, kpb⟩ := hR₃ k
    obtain ⟨hk₁, b₀, b₁, k3, kb₀, kb₁, kpb₁⟩ := hR₁ (Fin.cast (by omega) k)
    obtain ⟨hk₂, a₀, a₁, k2, ka₀, -, kpb₂⟩ := hR₂ (Fin.cast (by omega) (B'.reg (Fin.cast (by omega) k)))
    dsimp only [Fin.val_cast] at k2 k3 hk₂ ka₀ kb₀
    rw [ka₀] at kb₁; cases kb₁
    rw [kb₀] at ks₀; cases ks₀
    have q2 : (Fin.cast (by omega) (B.reg ⟨lo + k.val, hk⟩) : Fin (A.cod.len + 1)) = ⟨_, hk₂⟩ :=
      Fin.ext (by rw [Fin.val_cast]; exact k3)
    change O.pullback (L.comp (A.regC (Fin.cast (by omega) (B.reg ⟨lo + k.val, hk⟩)))
      (B.regC ⟨lo + k.val, hk⟩)) s₀ = some (s₁, g.regC k) at kpb
    rw [q2] at kpb
    have pf := hB.PF _ _ _ _ _ _ _ (hA.regC_ok ⟨_, hk₂⟩) (hBo.regC_ok ⟨_, hk₁⟩)
      (by rw [hA.regC_tgt, hBo.regC_src, show B.reg ⟨_, hk₁⟩ = ⟨_, by omega⟩ from Fin.ext k3]
          exact zz_reg_eq hAB _ _ _)
      (by rw [hBo.regC_tgt]; exact hg.2.2.2.1 _ _ kb₀ _) kpb₁ kpb₂
    exact (Prod.mk.inj (Option.some.inj (kpb.symm.trans pf))).2

end PbComp

/-! ## The induction over levels -/

theorem PbBnd.base (L : Level) : PbBnd (NbOps.base L) (PtOps.base L) where
  ne X e he := by subst he; exact ⟨[], (inImg_pt _).2 rfl⟩
  uniq X e e' he he' _ := by subst he he'; rfl
  RV X e N hX he h := by
    subst he
    simp only [NbOps.base, Option.some.injEq] at h
    subst h; exact hX
  PV f e e' g hf he h := by
    subst he
    simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hf, rfl, rfl⟩
  PF A B e e₁ B' e₂ A' _ _ _ he h1 h2 := by
    subst he
    simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [NbOps.base, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rfl

theorem PbBnd.zz {O : NbOps L} (hP : PtBnd P) (hN : NbBnd O P) (hB : PbBnd O P) (hL : Lawful L) :
    PbBnd O.zz P.zz where
  ne X e hg := goodZ_ne hB.ne hg
  uniq X e e' hg hg' him := goodZ_uniq hB.ne hB.uniq hg hg' him
  RV X e N hX hg h := restrictZ_ok hN hB.uniq hB.RV hB.PV hX hg h
  PV f e e' g hf hg h := by
    rcases e with _ | ⟨lo, hi, ss⟩
    · exact hg.elim
    · exact pullbackZ_ok hP hN hB hf hg h
  PF A B e e₁ B' e₂ A' hA hBo hAB hg h1 h2 := by
    rcases e with _ | ⟨lo, hi, ss⟩
    · exact hg.elim
    · exact pullbackZ_comp hP hN hB hL hA hBo hAB hg h1 h2

/-- The pullback facts in every dimension, over a lawful level. -/
theorem PbBnd.iter {L : Level} (hL : Lawful L) :
    (n : Nat) → PbBnd (NbOps.iter L n) (PtOps.iter L n)
  | 0 => PbBnd.base L
  | n + 1 => (PbBnd.iter hL n).zz (PtBnd.iter L n) (NbBnd.iter L n) (hL.iter n)

/-- A neighbourhood is computed only at a point. -/
theorem le_of_nbhd (L : Level) : ∀ (n : Nat) (X : (L.iter n).Obj) (q : List Height) (e : Emb),
    (NbOps.iter L n).nbhd X q = some e → (PtOps.iter L n).le X q q
  | 0, X, q, e, h => by
    rcases q with _ | ⟨x, q⟩
    · exact ⟨rfl, rfl⟩
    · simp [NbOps.iter, NbOps.base] at h
  | n + 1, X, q, e, h => by
    rcases q with _ | ⟨_ | j, q⟩
    · simp [NbOps.iter, NbOps.zz, nbhdZ] at h
    · rename_i i
      simp only [NbOps.iter, NbOps.zz, nbhdZ] at h
      split at h
      · rename_i hi
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨e', he', -⟩ := h
        exact ⟨rfl, hi, le_of_nbhd L n _ q e' he'⟩
      · cases h
    · simp only [NbOps.iter, NbOps.zz, nbhdZ] at h
      split at h
      · rename_i hj
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨e', he', -⟩ := h
        exact ⟨rfl, hj, le_of_nbhd L n _ q e' he'⟩
      · cases h

/-- **Restrictions of a valid diagram to its neighbourhoods are valid**, in every dimension. -/
theorem nbhd_restrict_ok {L : Level} (hL : Lawful L) (n : Nat) {X : (L.iter n).Obj}
    (hX : (L.iter n).ObjOK X) {q : List Height} {e : Emb} {N : (L.iter n).Obj}
    (he : (NbOps.iter L n).nbhd X q = some e) (hN : (NbOps.iter L n).restrict X e = some N) :
    (L.iter n).ObjOK N := by
  obtain ⟨e', he', hg, -⟩ := (NbBnd.iter L n).N X q hX (le_of_nbhd L n X q e he)
  rw [he, Option.some.injEq] at he'
  subst he'
  exact (PbBnd.iter hL n).RV X e N hX hg hN

/-- `NbhdValid` holds in every dimension. -/
theorem nbhdValid (P : CheckedPres) (hL : LabelLawful P.sig) (n : Nat) : NbhdValid P n :=
  fun _ _ _ _ hA he hN => nbhd_restrict_ok (lawful_labLevel hL) n hA he hN

/-- **Local typing is invariant under inserting identity levels at the top level**, without
side conditions. -/
theorem localTypedD_topDeg' {P : CheckedPres} (hL : LabelLawful P.sig) (n : Nat)
    {δ : ZMap (LL P.sig n)} (hδ : TopDeg δ) :
    LocalTypedD P (n + 1) δ.cod ↔ LocalTypedD P (n + 1) δ.dom :=
  localTypedD_topDeg hL n (nbhdValid P hL n) hδ

end Diagram.Typing
