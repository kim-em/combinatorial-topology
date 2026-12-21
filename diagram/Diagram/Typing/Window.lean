module

public import Diagram.Typing.Lift

/-!
# Diagram.Typing.Window — full windows of a zigzag over the base level

At the first level the embeddings are windows of heights `[lo, hi]` with the point embedding in
every slice (`full lo hi`). Their image is the heights of the window, they are downward closed,
and they restrict and pull back as windows: the pullback of `full lo hi` along `f` is
`full (f.reg lo) (f.reg hi)`, with the window components of `f`.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Theory.Shape Diagram.Core Diagram.Theory.Normalize.Relative

variable {B : Level}

/-- The window `[lo, hi]` with the point embedding in every slice. -/
def full (lo hi : Nat) : Emb := .win lo hi (List.replicate (2 * (hi - lo) + 1) .pt)

theorem inImg_full {lo hi : Nat} (hlh : lo ≤ hi) {p : List Height} :
    inImg p (full lo hi) ↔ ∃ h, p = [h] ∧ 2 * lo ≤ h.toNat ∧ h.toNat ≤ 2 * hi := by
  match p with
  | [] => simp [full, inImg]
  | h :: q =>
    rw [full, inImg_win, fib_iff]
    simp only [List.length_replicate, List.getElem_replicate, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h, ⟨rfl, ?_⟩, h1, by omega⟩
      cases q with
      | nil => rfl
      | cons _ _ => exact h3.elim
    · rintro ⟨h', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, by omega, trivial⟩

theorem getElem?_replicate_pt {n y : Nat} {e : Emb} (h : (List.replicate n Emb.pt)[y]? = some e) :
    e = .pt := by
  rw [List.getElem?_replicate] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem goodZ_full {X : Zigzag B} {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ X.len) :
    goodZ (PtOps.base B) X (full lo hi) := by
  refine ⟨h1, h2, List.length_replicate, fun i e he _ => getElem?_replicate_pt he,
    fun j e he _ => ⟨getElem?_replicate_pt he, fun e₀ he₀ a => ?_, fun e₁ he₁ a => ?_⟩⟩
  all_goals
    first
    | obtain rfl := getElem?_replicate_pt he₀
    | obtain rfl := getElem?_replicate_pt he₁
    obtain rfl := getElem?_replicate_pt he
    constructor
    · intro ha; exact ⟨[], trivial, by cases a <;> simp_all [inImg], rfl⟩
    · rintro ⟨c, -, ha, -⟩; rw [ha]; trivial

/-- A good window over the base level is full. -/
theorem full_of_good {X : Zigzag B} {lo hi : Nat} {D : List Emb}
    (hg : goodZ (PtOps.base B) X (.win lo hi D)) : Emb.win lo hi D = full lo hi := by
  obtain ⟨h1, h2, hl, hR, hS⟩ := hg
  congr 1
  apply List.ext_getElem (by rw [hl, List.length_replicate])
  intro y hy _
  rw [List.getElem_replicate]
  rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2
  · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    exact hR k _ (List.getElem?_eq_getElem hy) (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
    exact (hS k _ (List.getElem?_eq_getElem hy) (by omega)).1

/-- Full windows are downward closed. -/
theorem down_full {X : Zigzag B} {lo hi : Nat} (hlh : lo ≤ hi) (c p : List Height) (hp : inImg p (full lo hi))
    (hle : leZ (PtOps.base B) X c p) : inImg c (full lo hi) := by
  obtain ⟨h, rfl, h1, h2⟩ := (inImg_full hlh).1 hp
  rw [inImg_full hlh]
  match c, h, hle with
  | .regular i :: c₀, .regular k, hle =>
    obtain ⟨rfl, -, hc, -⟩ := hle
    exact ⟨_, by rw [hc], h1, h2⟩
  | .singular i :: c₀, .singular k, hle =>
    obtain ⟨rfl, -, hc, -⟩ := hle
    exact ⟨_, by rw [hc], h1, h2⟩
  | .regular i :: c₀, .singular k, hle =>
    obtain ⟨hk, (⟨rfl, hc, -⟩ | ⟨rfl, hc, -⟩)⟩ := hle
    · exact ⟨_, by rw [hc], by simp [Height.toNat] at h1 ⊢; omega,
        by simp [Height.toNat] at h2 ⊢; omega⟩
    · exact ⟨_, by rw [hc], by simp [Height.toNat] at h1 ⊢; omega,
        by simp [Height.toNat] at h2 ⊢; omega⟩
  | [], _, hle => exact hle.elim
  | .singular _ :: _, .regular _, hle => exact hle.elim

/-- The restriction to a full window: the window of slices and legs. -/
theorem restrict_full {X : Zigzag B} (hX : X.OK) {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ X.len) :
    ∃ N, restrictZ (NbOps.base B) X (full lo hi) = some N ∧ N.len = hi - lo ∧
      (∀ i (h : i < N.len + 1), ∃ hx : lo + i < X.len + 1, N.reg ⟨i, h⟩ = X.reg ⟨lo + i, hx⟩) ∧
      (∀ j (h : j < N.len), ∃ hx : lo + j < X.len, N.sing ⟨j, h⟩ = X.sing ⟨lo + j, hx⟩ ∧
        N.fwd ⟨j, h⟩ = X.fwd ⟨lo + j, hx⟩ ∧ N.bwd ⟨j, h⟩ = X.bwd ⟨lo + j, hx⟩) := by
  have hg := goodZ_full (X := X) h1 h2
  obtain ⟨N, hN', -⟩ := goodZ_restrict (NbBnd.base B) hX hg
  obtain ⟨hl, hR, hS⟩ := restrictZ_sem (NbBnd.base B) (PbBnd.base B).uniq hX hg hN'
  refine ⟨N, hN', hl, fun i h => ?_, fun j h => ?_⟩
  · obtain ⟨hx, e, he, hr⟩ := hR i h
    obtain rfl := getElem?_replicate_pt he
    exact ⟨hx, (Option.some.inj hr).symm⟩
  · obtain ⟨hx, e, e₀, e₁, he, he₀, he₁, hr, hf, hb⟩ := hS j h
    obtain rfl := getElem?_replicate_pt he
    refine ⟨hx, (Option.some.inj hr).symm, ?_, ?_⟩
    · exact (Prod.mk.inj (Option.some.inj hf)).2.symm
    · exact (Prod.mk.inj (Option.some.inj hb)).2.symm

/-- The pullback of a full window: the full window between the regular images, with the window
components of the map. -/
theorem pb_full {f : ZMap B} (hf : f.OK) {lo hi : Nat} (h1 : lo ≤ hi) (h2 : hi ≤ f.cod.len) :
    ∃ (hlo : lo < f.cod.len + 1) (hhi : hi < f.cod.len + 1) (g : ZMap B),
      pullbackZ (NbOps.base B) f (full lo hi) =
        some (full (f.reg ⟨lo, hlo⟩) (f.reg ⟨hi, hhi⟩), g) ∧
      restrictZ (NbOps.base B) f.dom (full (f.reg ⟨lo, hlo⟩) (f.reg ⟨hi, hhi⟩)) = some g.dom ∧
      restrictZ (NbOps.base B) f.cod (full lo hi) = some g.cod ∧
      g.dom.len = (f.reg ⟨hi, hhi⟩).val - (f.reg ⟨lo, hlo⟩).val ∧ g.cod.len = hi - lo ∧
      g.reg = regDual g.sing ∧
      (∀ j : Fin g.dom.len, ∃ hp : (f.reg ⟨lo, hlo⟩).val + j.val < f.dom.len,
        (f.sing ⟨_, hp⟩).val = lo + (g.sing j).val ∧ g.singC j = f.singC ⟨_, hp⟩) ∧
      (∀ k : Fin (g.cod.len + 1), ∃ hk : lo + k.val < f.cod.len + 1,
        g.regC k = f.regC ⟨_, hk⟩) := by
  have hg := goodZ_full (X := f.cod) h1 h2
  obtain ⟨⟨E', g⟩, hr, -, -⟩ := pullbackZ_spec (PtBnd.base B) (NbBnd.base B) hf hg
  obtain ⟨hlo, hhi, D, hE, hgE, -, hX', hY', hdN, hcN, hreg, -, hS, hR⟩ :=
    pullbackZ_sem (PtBnd.base B) (NbBnd.base B) (PbBnd.base B).uniq hf hg hr
  subst hE
  have hfull := full_of_good hgE
  rw [hfull] at hr hX'
  refine ⟨hlo, hhi, g, hr, hX', hY', hdN, hcN, hreg, fun j => ?_, fun k => ?_⟩
  · obtain ⟨hp, e₀, e₁, hs, he₀, -, hpb⟩ := hS j
    obtain rfl := getElem?_replicate_pt he₀
    exact ⟨hp, hs, (Prod.mk.inj (Option.some.inj hpb)).2.symm⟩
  · obtain ⟨hk, e₀, e₁, -, he₀, -, hpb⟩ := hR k
    obtain rfl := getElem?_replicate_pt he₀
    exact ⟨hk, (Prod.mk.inj (Option.some.inj hpb)).2.symm⟩

/-- Recognising the restriction to a full window. -/
theorem restrict_full_eq {X Y : Zigzag B} (hX : X.OK) {lo hi : Nat} (h1 : lo ≤ hi)
    (h2 : hi ≤ X.len) (hl : Y.len = hi - lo)
    (hr : ∀ i (h : i < Y.len + 1) (hx : lo + i < X.len + 1), X.reg ⟨lo + i, hx⟩ = Y.reg ⟨i, h⟩)
    (hs : ∀ j (h : j < Y.len) (hx : lo + j < X.len), X.sing ⟨lo + j, hx⟩ = Y.sing ⟨j, h⟩ ∧
      X.fwd ⟨lo + j, hx⟩ = Y.fwd ⟨j, h⟩ ∧ X.bwd ⟨lo + j, hx⟩ = Y.bwd ⟨j, h⟩) :
    restrictZ (NbOps.base B) X (full lo hi) = some Y := by
  obtain ⟨N, hN, hNl, hR, hS⟩ := restrict_full hX h1 h2
  rw [hN]
  congr 1
  refine zigzag_ext (by omega) (fun ⟨i, h⟩ => ?_) (fun ⟨j, h⟩ => ?_) (fun ⟨j, h⟩ => ?_)
    (fun ⟨j, h⟩ => ?_)
  · obtain ⟨hx, e⟩ := hR i h
    rw [e]; exact hr i (by omega) hx
  all_goals
    obtain ⟨hx, e1, e2, e3⟩ := hS j h
    have := hs j (by omega) hx
  · rw [e1]; exact this.1
  · rw [e2]; exact this.2.1
  · rw [e3]; exact this.2.2

/-- Recognising the pullback of a full window. -/
theorem pb_full_eq {f g₀ : ZMap B} (hf : f.OK) {lo hi lo' hi' : Nat} (h1 : lo ≤ hi)
    (h2 : hi ≤ f.cod.len) (hlo : ∀ h, (f.reg ⟨lo, h⟩).val = lo')
    (hhi : ∀ h, (f.reg ⟨hi, h⟩).val = hi')
    (hd : restrictZ (NbOps.base B) f.dom (full lo' hi') = some g₀.dom)
    (hc : restrictZ (NbOps.base B) f.cod (full lo hi) = some g₀.cod)
    (hreg : g₀.reg = regDual g₀.sing)
    (hs : ∀ j (hj : j < g₀.dom.len) (hp : lo' + j < f.dom.len),
      (f.sing ⟨lo' + j, hp⟩).val = lo + (g₀.sing ⟨j, hj⟩).val ∧
        f.singC ⟨lo' + j, hp⟩ = g₀.singC ⟨j, hj⟩)
    (hrc : ∀ k (hk : k < g₀.cod.len + 1) (hk' : lo + k < f.cod.len + 1),
      f.regC ⟨lo + k, hk'⟩ = g₀.regC ⟨k, hk⟩) :
    pullbackZ (NbOps.base B) f (full lo hi) = some (full lo' hi', g₀) := by
  obtain ⟨hlo', hhi', g, hpb, hX', hY', -, -, hreg', hS, hR⟩ := pb_full hf h1 h2
  rw [hlo, hhi] at hpb hX'
  rw [hpb]
  have hdd : g.dom = g₀.dom := Option.some.inj (hX'.symm.trans hd)
  have hcc : g.cod = g₀.cod := Option.some.inj (hY'.symm.trans hc)
  congr 2
  refine zmap_ext_dual hdd hcc (fun j => ?_) (fun j => ?_) hreg' hreg (fun k => ?_)
  · obtain ⟨hp, hsj, -⟩ := hS j
    simp only [hlo] at hp hsj
    have := (hs j.val (by rw [← hdd]; exact j.isLt) hp).1
    rw [hsj] at this
    simp only [Fin.cast]
    omega
  · obtain ⟨hp, -, hsc⟩ := hS j
    simp only [hlo] at hp hsc
    rw [hsc]
    exact (hs j.val (by rw [← hdd]; exact j.isLt) hp).2
  · obtain ⟨hk, hrk⟩ := hR k
    rw [hrk]
    exact hrc k.val (by rw [← hcc]; exact k.isLt) hk

end Diagram.Typing
