module

public import FCT.Geometry.CombFlatProframing

/-!
# Fibres of framed contractions are linear

Dorn–Douglas, *Framed combinatorial topology* (arXiv:2112.14700), §1.2.3 and §3.1.1.  The integral proframing of a
combinatorially flat framing (`FCT.Geometry.ContractionLinear`; compare DD Lemma 3.4 and Prop 1.189 for flat
framings) is the tower of its framed contractions; its combinatorial flatness rests on the linearity of the
fibres of a framed contraction (compare DD Obs 1.184 for flat proframings).  This file proves the vertex part
of that observation: for a framed `k`-contraction `q` of a framing in which no vertex has two
outgoing or two incoming frame `k`-vectors, which spacer uniqueness provides, every fibre of `q` is
a directed path of frame `k`-vectors.

* `Framing.IsMap.lab_eq`: framed maps keep the labels of nondegenerate `1`-simplices.
* `IsKContraction.lift`: simplices of the target lift; `IsKContraction.lab_eq_of_eq`: vectors inside a
  fibre have the contracted label.
* `Framing.OutUnique`, `Framing.InUnique`, from spacer uniqueness (`SpacerUnique.outUnique`,
  `SpacerUnique.inUnique`), and preserved by framed contractions.
* **`IsKContraction.exists_ht`**: fibre heights for which the vertices over a point are
  distinguished by their heights and the `1`-simplices inside a fibre go one step up.
* `IsKContraction.two`: a simplex meets at most one fibre twice.
* **`IsKContraction.linear`**: for the framed contraction of a combinatorially flat framing, the map, lifting,
  height and fibre conditions of a linear step (`IsLinearStep`).  The conditions on sections over
  higher simplices (`total`, `step`, `ext`) are not proved here.
-/

@[expose] public section

noncomputable section

namespace FCT.Geometry

universe u

open Set

variable {V W : Type u} {n : ℕ}

lemma OrdComplex.comp_pair {X Y : Type*} (g : X → Y) (a b : X) : g ∘ ![a, b] = ![g a, g b] := by
  funext i
  fin_cases i <;> rfl

/-- An ordered complex has only one orientation of each `1`-simplex. -/
lemma OrdComplex.not_isSimplex_pair_swap (K : OrdComplex V) {a b : V} (h : K.IsSimplex ![a, b]) :
    ¬ K.IsSimplex ![b, a] := fun h' => by
  have e := K.ordered h h' (by rw [OrdComplex.range_pair, OrdComplex.range_pair, pair_comm])
  exact K.ne_of_isSimplex_pair h (congrFun e 0)

lemma OrdComplex.isSimplex_pair_image {K : OrdComplex V} {L : OrdComplex W} {g : V → W}
    (hg : K.IsMap L g) {a b : V} (h : K.IsSimplex ![a, b]) (e : g a ≠ g b) :
    L.IsSimplex ![g a, g b] := by
  rw [← OrdComplex.comp_pair]
  exact hg.isSimplex_comp h (by rw [OrdComplex.comp_pair]; exact IsLinearStep.injective_pair e)

/-- **Framed maps keep the labels of nondegenerate `1`-simplices.** -/
theorem Framing.IsMap.lab_eq {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {g : V → W} (hg : F.IsMap G g) {a b : V} (h : K.IsSimplex ![a, b])
    (h' : L.IsSimplex ![g a, g b]) : G.lab h' = F.lab h := by
  have e : g ∘ ![a, b] = ![g a, g b] ∘ (OrderHom.id : Fin 2 →o Fin 2) := OrdComplex.comp_pair g a b
  rcases hg.2 h h' OrderHom.id Function.surjective_id e (Fin.castSucc_lt_succ (i := (0 : Fin 1)))
    with e' | ⟨_, e'⟩
  · exact absurd e' (Fin.castSucc_lt_succ (i := (0 : Fin 1))).ne
  · unfold Framing.lab
    rw [← EmbFrame.label_spine, ← EmbFrame.label_spine]
    exact e'

lemma Framing.IsMap.lab_eq' {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {g : V → W} (hg : F.IsMap G g) {a b : V} {x y : W}
    (h : K.IsSimplex ![a, b]) (h' : L.IsSimplex ![x, y]) (ex : g a = x) (ey : g b = y) :
    G.lab h' = F.lab h := by
  subst ex ey
  exact hg.lab_eq h h'

/-! ### Framed `k`-contractions -/

section KContraction

variable {k : Fin n}

/-- **Simplices of the target of a framed `k`-contraction lift.** -/
theorem IsKContraction.lift {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) :
    ∀ ⦃m : ℕ⦄ ⦃y : Fin (m + 1) → W⦄, L.IsSimplex y → ∃ x, K.IsSimplex x ∧ q ∘ x = y := by
  induction hq with
  | refl F => exact fun _ y hy => ⟨y, hy, rfl⟩
  | cons hc _ _ ih =>
    intro m y hy
    obtain ⟨x, hx, rfl⟩ := ih hy
    obtain ⟨-, x', hx', rfl⟩ := (hc.isSimplex_iff x).1 hx
    exact ⟨x', hx', rfl⟩

/-- **Vectors inside a fibre of a framed `k`-contraction have label `k`.** -/
theorem IsKContraction.lab_eq_of_eq {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) :
    ∀ ⦃a b : V⦄ (h : K.IsSimplex ![a, b]), q a = q b → F.lab h = k := by
  induction hq with
  | refl F => exact fun a b h e => absurd e (OrdComplex.ne_of_isSimplex_pair _ h)
  | @cons V U W K M L F H G q r u w hc hH _ ih =>
    intro a b h e
    by_cases e' : q a = q b
    · rcases hc.rel e' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl (K.ne_of_isSimplex_pair h)
      · exact hc.top
      · exact absurd h (K.not_isSimplex_pair_swap hc.edge)
    · have h' : M.IsSimplex ![q a, q b] := OrdComplex.isSimplex_pair_image hc.isMap h e'
      rw [← hH.lab_eq h h']
      exact ih h' e

end KContraction

/-! ### Uniqueness of frame `k`-vectors at a vertex -/

namespace Framing

variable {K : OrdComplex V}

/-- **No vertex has two outgoing frame `k`-vectors.** -/
def OutUnique (F : Framing K n) (k : Fin n) : Prop :=
  ∀ ⦃a b b' : V⦄ (h : K.IsSimplex ![a, b]) (h' : K.IsSimplex ![a, b']), F.lab h = k →
    F.lab h' = k → b = b'

/-- **No vertex has two incoming frame `k`-vectors.** -/
def InUnique (F : Framing K n) (k : Fin n) : Prop :=
  ∀ ⦃a a' b : V⦄ (h : K.IsSimplex ![a, b]) (h' : K.IsSimplex ![a', b]), F.lab h = k →
    F.lab h' = k → a = a'

end Framing

section Lifts

variable {K : OrdComplex V} {F : Framing K n} {k : Fin n}

lemma label_pair {a b : V} (h : K.IsSimplex ![a, b]) :
    (F.fr ![a, b] h).label (Fin.castSucc_lt_succ (i := (0 : Fin 1))) = F.lab h :=
  EmbFrame.label_spine _ _

/-- Spacer uniqueness at vertices: at most one outgoing frame `k`-vector. -/
theorem SpacerUnique.outUnique (hF : SpacerUnique F k) : F.OutUnique k := by
  intro a b b' h h' e e'
  have hv := K.vertex a
  have hne := K.ne_of_isSimplex_pair h
  have hne' := K.ne_of_isSimplex_pair h'
  have key : ∀ {c : V} (hc : K.IsSimplex ![a, c]), a ≠ c → F.lab hc = k →
      IsPosSpacer F k (fun _ : Fin 1 => a) ![a, c] := fun hc hac hl =>
    ⟨hc, by rintro _ ⟨_, rfl⟩; exact ⟨0, rfl⟩, 0, 1, Fin.castSucc_lt_succ (i := (0 : Fin 1)),
      ⟨0, rfl⟩, by rintro ⟨_, e⟩; exact hac (by simpa using e), (label_pair hc).trans hl⟩
  have := (hF hv fun x y hxy => absurd hxy (by
    rw [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y]; exact lt_irrefl _)).1 _ _
    (key h hne e) (key h' hne' e')
  exact congrFun this 1

/-- Spacer uniqueness at vertices: at most one incoming frame `k`-vector. -/
theorem SpacerUnique.inUnique (hF : SpacerUnique F k) : F.InUnique k := by
  intro a a' b h h' e e'
  have hv := K.vertex b
  have hne := K.ne_of_isSimplex_pair h
  have hne' := K.ne_of_isSimplex_pair h'
  have key : ∀ {c : V} (hc : K.IsSimplex ![c, b]), c ≠ b → F.lab hc = k →
      IsNegSpacer F k (fun _ : Fin 1 => b) ![c, b] := fun hc hcb hl =>
    ⟨hc, by rintro _ ⟨_, rfl⟩; exact ⟨1, rfl⟩, 0, 1, Fin.castSucc_lt_succ (i := (0 : Fin 1)),
      by rintro ⟨_, e⟩; exact hcb (by simpa using e.symm), ⟨0, rfl⟩, (label_pair hc).trans hl⟩
  have := (hF hv fun x y hxy => absurd hxy (by
    rw [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y]; exact lt_irrefl _)).2 _ _
    (key h hne e) (key h' hne' e')
  exact congrFun this 0

end Lifts

/-! ### Uniqueness of `k`-vectors through a framed edge contraction -/

section Contraction

variable {U : Type u} {K : OrdComplex V} {M : OrdComplex U} {F : Framing K n} {H : Framing M n}
  {k : Fin n} {q : V → U} {u w : V}

/-- A `1`-simplex of the target of an edge contraction is the image of one of the source. -/
lemma IsContraction.exists_pair (hc : IsContraction K M q u w) {x y : U} (h : M.IsSimplex ![x, y]) :
    ∃ a b, K.IsSimplex ![a, b] ∧ q a = x ∧ q b = y := by
  obtain ⟨-, z, hz, e⟩ := (hc.isSimplex_iff _).1 h
  refine ⟨z 0, z 1, ?_, congrFun e 0, congrFun e 1⟩
  rw [← OrdComplex.fin_two_eq z]
  exact hz

lemma Framing.OutUnique.of_eq {F : Framing K n} (hD : F.OutUnique k) {a a' b b' : V}
    (h : K.IsSimplex ![a, b]) (h' : K.IsSimplex ![a', b']) (e : a = a') (hl : F.lab h = k)
    (hl' : F.lab h' = k) : b = b' := by
  subst e
  exact hD h h' hl hl'

lemma Framing.InUnique.of_eq {F : Framing K n} (hD : F.InUnique k) {a a' b b' : V}
    (h : K.IsSimplex ![a, b]) (h' : K.IsSimplex ![a', b']) (e : b = b') (hl : F.lab h = k)
    (hl' : F.lab h' = k) : a = a' := by
  subst e
  exact hD h h' hl hl'

theorem Framing.OutUnique.contract (hD : F.OutUnique k) (hc : IsFramedContraction F k M q u w)
    (hH : F.IsMap H q) : H.OutUnique k := by
  intro x y y' h h' e e'
  obtain ⟨a, b, hab, ha, hb⟩ := hc.exists_pair h
  obtain ⟨a', b', hab', ha', hb'⟩ := hc.exists_pair h'
  rw [hH.lab_eq' hab h ha hb] at e
  rw [hH.lab_eq' hab' h' ha' hb'] at e'
  rcases hc.rel (ha.trans ha'.symm) with h₀ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← hb, ← hb', hD.of_eq hab hab' h₀ e e']
  · have := hD.of_eq hab hc.edge h₁ e hc.top
    exact (M.ne_of_isSimplex_pair h (by rw [← ha, ← hb, this, h₁, hc.eq])).elim
  · have := hD.of_eq hab' hc.edge h₂ e' hc.top
    exact (M.ne_of_isSimplex_pair h' (by rw [← ha', ← hb', this, h₂, hc.eq])).elim

theorem Framing.InUnique.contract (hD : F.InUnique k) (hc : IsFramedContraction F k M q u w)
    (hH : F.IsMap H q) : H.InUnique k := by
  intro x x' y h h' e e'
  obtain ⟨a, b, hab, ha, hb⟩ := hc.exists_pair h
  obtain ⟨a', b', hab', ha', hb'⟩ := hc.exists_pair h'
  rw [hH.lab_eq' hab h ha hb] at e
  rw [hH.lab_eq' hab' h' ha' hb'] at e'
  rcases hc.rel (hb.trans hb'.symm) with h₀ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← ha, ← ha', hD.of_eq hab hab' h₀ e e']
  · have := hD.of_eq hab' hc.edge h₂ e' hc.top
    exact (M.ne_of_isSimplex_pair h' (by rw [← ha', ← hb', this, h₂, hc.eq])).elim
  · have := hD.of_eq hab hc.edge h₁ e hc.top
    exact (M.ne_of_isSimplex_pair h (by rw [← ha, ← hb, this, h₁, hc.eq])).elim

end Contraction

/-! ### Fibre heights -/

/-- **The fibres of a framed `k`-contraction are directed paths of frame `k`-vectors**, when no vertex
has two outgoing or two incoming frame `k`-vectors: there are heights distinguishing the vertices
of each fibre, for which the `1`-simplices inside a fibre go exactly one step up. -/
theorem IsKContraction.exists_ht {k : Fin n} {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) :
    F.OutUnique k → F.InUnique k → ∃ h : V → ℕ, (∀ ⦃a b : V⦄, q a = q b → h a = h b → a = b) ∧
      ∀ ⦃a b : V⦄, q a = q b → (K.IsSimplex ![a, b] ↔ h b = h a + 1) := by
  induction hq with
  | refl F =>
    refine fun _ _ => ⟨fun _ => 0, fun a b e _ => e, fun a b e => ?_⟩
    subst e
    exact iff_of_false (fun h => OrdComplex.ne_of_isSimplex_pair _ h rfl) (by simp)
  | @cons V U W K M L F H G q r u w hc hH hr ih =>
    intro hD hD'
    obtain ⟨h', hinj, hedge⟩ := ih (hD.contract hc hH) (hD'.contract hc hH)
    classical
    have hqe := (IsKContraction.cons hc hH hr).lab_eq_of_eq
    have huw : u ≠ w := K.ne_of_isSimplex_pair hc.edge
    /- Raise by one `w` and the vertices above `u` in its fibre. -/
    let s : V → ℕ := fun a => if a = w ∨ (r (q a) = r (q u) ∧ h' (q u) < h' (q a)) then 1 else 0
    let ht : V → ℕ := fun a => h' (q a) + s a
    have hm : ∀ {a}, q a = q u → a = u ∨ a = w := fun {a} e => by
      rcases hc.rel e with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    /- The heights in the fibre of `u`. -/
    have hval : ∀ a, r (q a) = r (q u) →
        (h' (q a) < h' (q u) ∧ ht a = h' (q a)) ∨ (a = u ∧ h' (q a) = h' (q u) ∧ ht a = h' (q u)) ∨
        (a = w ∧ h' (q a) = h' (q u) ∧ ht a = h' (q u) + 1) ∨ (h' (q u) < h' (q a) ∧ ht a = h' (q a) + 1) := by
      intro a ha
      by_cases hau : a = u
      · subst hau
        refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
        simp [ht, s, huw]
      by_cases haw : a = w
      · subst haw
        refine Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hc.eq], ?_⟩))
        simp [ht, s, hc.eq]
      have hne : h' (q a) ≠ h' (q u) := fun e => by
        rcases hm (hinj ha e) with h | h
        · exact hau h
        · exact haw h
      rcases lt_or_gt_of_ne hne with h | h
      · refine Or.inl ⟨h, ?_⟩
        simp only [ht, s, haw, false_or, ha, true_and]
        rw [ite_eq_right_iff.2 fun h' => absurd h' (by omega)]
        rfl
      · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
        simp only [ht, s, haw, false_or, ha, true_and]
        rw [ite_eq_left_iff.2 fun h' => absurd h h']
    have hoff : ∀ a, r (q a) ≠ r (q u) → ht a = h' (q a) := fun a ha => by
      have haw : a ≠ w := fun e => ha (by rw [e, hc.eq])
      simp only [ht, s, haw, false_or, ha, false_and, ite_false, add_zero]
    have hu : ht u = h' (q u) := by simp [ht, s, huw]
    have hw : ht w = h' (q u) + 1 := by simp [ht, s, hc.eq]
    have hqw : q w = q u := hc.eq.symm
    /- Two vertices with the same image. -/
    have same : ∀ {a b}, q a = q b → a = b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u) := fun e =>
      hc.rel e
    refine ⟨ht, fun a b e e' => ?_, fun a b e => ?_⟩
    · /- Injectivity. -/
      change r (q a) = r (q b) at e
      suffices hq : q a = q b by
        rcases same hq with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact h
        · rw [h₁, h₂, hu, hw] at e'; omega
        · rw [h₁, h₂, hu, hw] at e'; omega
      by_cases hf : r (q a) = r (q u)
      · have hf' : r (q b) = r (q u) := e.symm.trans hf
        rcases hval a hf with ⟨h₁, h₂⟩ | ⟨h₁, h₅, h₂⟩ | ⟨h₁, h₅, h₂⟩ | ⟨h₁, h₂⟩ <;>
          rcases hval b hf' with ⟨h₃, h₄⟩ | ⟨h₃, h₆, h₄⟩ | ⟨h₃, h₆, h₄⟩ | ⟨h₃, h₄⟩ <;>
          exact hinj e (by omega)
      · rw [hoff a hf, hoff b fun h => hf (e.trans h)] at e'
        exact hinj e e'
    · /- Fibre `1`-simplices. -/
      change r (q a) = r (q b) at e
      have hA' : a = u ∨ a = w → h' (q a) = h' (q u) := fun h => by
        rcases h with h | h <;> rw [h]; rw [hqw]
      have hB' : b = u ∨ b = w → h' (q b) = h' (q u) := fun h => by
        rcases h with h | h <;> rw [h]; rw [hqw]
      constructor
      · intro hab
        have hl := hqe hab e
        by_cases hq : q a = q b
        · rcases same hq with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact absurd h (K.ne_of_isSimplex_pair hab)
          · change ht b = ht a + 1
            rw [h₁, h₂, hu, hw]
          · exact (K.not_isSimplex_pair_swap hc.edge (by rw [← h₁, ← h₂]; exact hab)).elim
        have hab' := OrdComplex.isSimplex_pair_image hc.isMap hab hq
        have h₀ := (hedge e).1 hab'
        have hau : a ≠ u := fun h => hq (by
          have := hD.of_eq hab hc.edge h hl hc.top
          rw [this, h, hc.eq])
        have hbw : b ≠ w := fun h => hau (hD'.of_eq hab hc.edge h hl hc.top)
        have hab_ne : ¬ ((a = u ∨ a = w) ∧ (b = u ∨ b = w)) := fun ⟨h₁, h₂⟩ => hq (by
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;>
            first | exact hc.eq | exact hc.eq.symm)
        change ht b = ht a + 1
        by_cases hf : r (q a) = r (q u)
        · have hf' : r (q b) = r (q u) := e.symm.trans hf
          rcases hval a hf with ⟨h₁, h₂⟩ | ⟨h₁, h₅, h₂⟩ | ⟨h₁, h₅, h₂⟩ | ⟨h₁, h₂⟩ <;>
            rcases hval b hf' with ⟨h₃, h₄⟩ | ⟨h₃, h₆, h₄⟩ | ⟨h₃, h₆, h₄⟩ | ⟨h₃, h₄⟩ <;>
            (try exact absurd h₁ hau) <;> (try exact absurd h₃ hbw) <;>
            (try exact (hab_ne ⟨Or.inr h₁, Or.inl h₃⟩).elim) <;>
            omega
        · rw [hoff a hf, hoff b fun h => hf (e.trans h)]
          exact h₀
      · intro hht
        change ht b = ht a + 1 at hht
        by_cases hq : q a = q b
        · rcases same hq with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rw [h] at hht; omega
          · rw [h₁, h₂]; exact hc.edge
          · rw [h₁, h₂, hu, hw] at hht; omega
        have hab_ne : ¬ ((a = u ∨ a = w) ∧ (b = u ∨ b = w)) := fun ⟨h₁, h₂⟩ => hq (by
          rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] <;>
            first | exact hc.eq | exact hc.eq.symm)
        have key : h' (q b) = h' (q a) + 1 ∧ a ≠ u ∧ b ≠ w := by
          by_cases hf : r (q a) = r (q u)
          · have hf' : r (q b) = r (q u) := e.symm.trans hf
            rcases hval a hf with ⟨h₁, h₂⟩ | ⟨h₁, h₅, h₂⟩ | ⟨h₁, h₅, h₂⟩ | ⟨h₁, h₂⟩ <;>
              rcases hval b hf' with ⟨h₃, h₄⟩ | ⟨h₃, h₆, h₄⟩ | ⟨h₃, h₆, h₄⟩ | ⟨h₃, h₄⟩ <;>
              (try exact (hab_ne ⟨Or.inl h₁, Or.inl h₃⟩).elim) <;>
              (try exact (hab_ne ⟨Or.inl h₁, Or.inr h₃⟩).elim) <;>
              (try exact (hab_ne ⟨Or.inr h₁, Or.inl h₃⟩).elim) <;>
              (try exact (hab_ne ⟨Or.inr h₁, Or.inr h₃⟩).elim) <;>
              first
                | omega
                | exact ⟨by omega,
                    fun h => by
                      have := hA' (Or.inl h)
                      first | omega | exact huw (h.symm.trans h₁),
                    fun h => by
                      have := hB' (Or.inr h)
                      first | omega | exact huw (h₃.symm.trans h)⟩
          · rw [hoff a hf, hoff b fun h => hf (e.trans h)] at hht
            exact ⟨hht, fun h => hf (by rw [h]), fun h => hf (by rw [e, h, hc.eq])⟩
        obtain ⟨hk, hau, hbw⟩ := key
        have hab' := (hedge e).2 hk
        obtain ⟨a', b', hab'', ha', hb'⟩ := hc.exists_pair hab'
        have hl := hqe hab'' (by
          show r (q a') = r (q b')
          rw [ha', hb']
          exact e)
        have ea : a' = a := by
          rcases same ha' with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact h
          · exfalso
            have := hD.of_eq hab'' hc.edge h₁ hl hc.top
            exact hq (by rw [← ha', ← hb', this, h₁, hc.eq])
          · exact absurd h₂ hau
        have eb : b' = b := by
          rcases same hb' with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact h
          · exact absurd h₂ hbw
          · exfalso
            have := hD'.of_eq hab'' hc.edge h₁ hl hc.top
            exact hq (by rw [← ha', ← hb', this, h₁, hc.eq])
        rw [← ea, ← eb]
        exact hab''

/-! ### A simplex meets at most one fibre twice -/

/-- **A simplex meets at most one fibre of a framed `k`-contraction twice**, the vectors inside fibres
being final frame vectors, hence spine vectors with the same label. -/
theorem IsKContraction.two {k : Fin n} {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) (hk : F.IsBelow k) ⦃σ : Set V⦄
    (hσ : K.IsFace σ) ⦃a b c d : V⦄ (ha : a ∈ σ) (hb : b ∈ σ) (hc : c ∈ σ) (hd : d ∈ σ)
    (hab : a ≠ b) (hcd : c ≠ d) (e : q a = q b) (e' : q c = q d) : q a = q c := by
  obtain ⟨m, x, hx, rfl⟩ := hσ
  /- A pair of distinct vertices of `x` in one fibre spans a spine vector with label `k`. -/
  have spine₀ : ∀ {i j : Fin (m + 1)}, i < j → q (x i) = q (x j) →
      ∃ s : Fin m, (F.fr x hx) s = k ∧ s.castSucc = i ∧ s.succ = j := by
    intro i j h eij
    have hl := hq.lab_eq_of_eq (K.isSimplex_pair hx h) eij
    have hs := F.succ_of_top hk hx h hl
    have hl' : (F.fr x hx).label h = k := (F.label_eq_lab hx h).trans hl
    let s : Fin m := ⟨i.val, by omega⟩
    have e1 : s.castSucc = i := Fin.ext rfl
    have e2 : s.succ = j := Fin.ext (by simp [s, hs])
    refine ⟨s, ?_, e1, e2⟩
    rw [← EmbFrame.label_spine, (F.fr x hx).label_congr _ e1 e2]
    exact hl'
  have spine : ∀ {i j : Fin (m + 1)}, i ≠ j → q (x i) = q (x j) →
      ∃ s : Fin m, (F.fr x hx) s = k ∧ (s.castSucc = i ∨ s.castSucc = j) := by
    intro i j hij eij
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨s, hs, e1, -⟩ := spine₀ h eij
      exact ⟨s, hs, Or.inl e1⟩
    · obtain ⟨s, hs, e1, -⟩ := spine₀ h eij.symm
      exact ⟨s, hs, Or.inr e1⟩
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨i', rfl⟩ := hc
  obtain ⟨j', rfl⟩ := hd
  obtain ⟨s, hs, hs'⟩ := spine (fun h => hab (congrArg x h)) e
  obtain ⟨s', hs₁, hs₁'⟩ := spine (fun h => hcd (congrArg x h)) e'
  obtain rfl : s = s' := (F.fr x hx).injective (hs.trans hs₁.symm)
  have h₁ : q (x i) = q (x s.castSucc) := by rcases hs' with h | h <;> rw [h]; exact e
  have h₂ : q (x i') = q (x s.castSucc) := by rcases hs₁' with h | h <;> rw [h]; exact e'
  exact h₁.trans h₂.symm

/-! ### Linearity of fibres on vertices (compare DD Obs 1.184) -/

/-- **The framed contraction of a combinatorially flat framing satisfies the vertex conditions of a linear
step** (compare DD Obs 1.184, on vertices): it is simplicial, simplices lift, and for suitable fibre
heights the vertices of a fibre are distinguished by their heights, the `1`-simplices inside a
fibre go one step up, and a simplex meets at most one fibre twice. -/
theorem IsKContraction.linear {k : Fin n} {K : OrdComplex V} {L : OrdComplex W} {F : Framing K n}
    {G : Framing L n} {q : V → W} (hq : IsKContraction k F G q) (hk : F.IsBelow k)
    (hfu : SpacerUnique F k) : ∃ h : V → ℕ, K.IsMap L q ∧
      (∀ ⦃m : ℕ⦄ ⦃y : Fin (m + 1) → W⦄, L.IsSimplex y → ∃ x, K.IsSimplex x ∧ q ∘ x = y) ∧
      (∀ ⦃a b : V⦄, q a = q b → h a = h b → a = b) ∧
      (∀ ⦃a b : V⦄, q a = q b → (K.IsSimplex ![a, b] ↔ h b = h a + 1)) ∧
      ∀ ⦃σ : Set V⦄, K.IsFace σ → ∀ ⦃a b c d : V⦄, a ∈ σ → b ∈ σ → c ∈ σ → d ∈ σ → a ≠ b →
        c ≠ d → q a = q b → q c = q d → q a = q c := by
  obtain ⟨h, hinj, hedge⟩ := hq.exists_ht hfu.outUnique hfu.inUnique
  exact ⟨h, hq.isMap.1, hq.lift, hinj, hedge, hq.two hk⟩

end FCT.Geometry
