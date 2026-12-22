module

public import Diagram.Typing.OrientCone

/-!
# Diagram.Typing.CancelRows — the label row of a cancellation step after an incidence

A cancellation step `g → g⁰` of an invertible generator is unlabelled and keeps the label of the
incidence before it: `x → g` labelled `l`, followed by `g → g⁰`, is labelled `l`
(`coneOf_cancelRow`). Compilation adds this row for every port `l` of an invertible `g`
(`cancelRows`). `addRows` keeps the first row for each key and rejects a conflicting one
(`addRows_find`), and the rows of earlier generators have earlier targets (`compileAux_inv`), so
the row is the one `compose?` finds.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Internal

/-! ## Adding rows -/

section Rows

/-- The key of a row, as `addRows` and `compose?` compare it. -/
def rowKey (r : LabelRule) (r' : LabelRule) : Bool :=
  r'.first == r.first && r'.mid == r.mid && r'.second == r.second && r'.tgt == r.tgt

theorem rowKey_self (r : LabelRule) : rowKey r r = true := by simp [rowKey]

theorem addRows_prefix : ∀ (acc rs out : List LabelRule), addRows acc rs = .ok out → acc <+: out
  | acc, [], out, h => by
    simp only [addRows, pure, Except.pure, Except.ok.injEq] at h; subst h; exact List.prefix_rfl
  | acc, r :: rs, out, h => by
    simp only [addRows] at h
    split at h
    · split at h
      · exact addRows_prefix acc rs out h
      · cases h
    · exact (List.prefix_append acc [r]).trans (addRows_prefix _ rs out h)

theorem addRows_mem : ∀ (acc rs out : List LabelRule), addRows acc rs = .ok out →
    ∀ x ∈ out, x ∈ acc ∨ x ∈ rs
  | acc, [], out, h, x, hx => by
    simp only [addRows, pure, Except.pure, Except.ok.injEq] at h; subst h; exact Or.inl hx
  | acc, r :: rs, out, h, x, hx => by
    simp only [addRows] at h
    split at h
    · split at h
      · rcases addRows_mem acc rs out h x hx with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')
      · cases h
    · rcases addRows_mem _ rs out h x hx with h' | h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact Or.inl h'
        · rw [List.mem_singleton.mp h']; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h')

/-- **The first row with a key has the result of every added row with that key.** -/
theorem addRows_find : ∀ (acc rs out : List LabelRule), addRows acc rs = .ok out →
    (∀ r ∈ acc, ∃ r', acc.find? (rowKey r) = some r' ∧ r'.result = r.result) →
    ∀ r ∈ acc ++ rs, ∃ r', out.find? (rowKey r) = some r' ∧ r'.result = r.result
  | acc, [], out, h, hacc, r, hr => by
    simp only [addRows, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact hacc r (by simpa using hr)
  | acc, r₀ :: rs, out, h, hacc, r, hr => by
    obtain ⟨l, rfl⟩ := addRows_prefix _ _ _ h
    simp only [addRows] at h
    have key : (fun r' : LabelRule => r'.first == r₀.first && r'.mid == r₀.mid &&
        r'.second == r₀.second && r'.tgt == r₀.tgt) = rowKey r₀ := rfl
    rw [key] at h
    split at h
    · rename_i r'' hf
      split at h
      · rename_i hres
        rcases List.mem_append.mp hr with hr | hr
        · exact addRows_find acc rs _ h hacc r (List.mem_append_left _ hr)
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨r'', by rw [List.find?_append, hf]; rfl, by simpa using hres⟩
        · exact addRows_find acc rs _ h hacc r (List.mem_append_right _ hr)
      · cases h
    · rename_i hf
      have hacc' : ∀ x ∈ acc ++ [r₀], ∃ r', (acc ++ [r₀]).find? (rowKey x) = some r' ∧
          r'.result = x.result := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨r', h1, h2⟩ := hacc x hx
          exact ⟨r', by rw [List.find?_append, h1]; rfl, h2⟩
        · rw [List.mem_singleton.mp hx]
          refine ⟨r₀, ?_, rfl⟩
          rw [List.find?_append, hf]
          simp [rowKey_self]
      have := addRows_find (acc ++ [r₀]) rs _ h hacc' r
      rw [List.append_assoc] at this
      exact this (by simpa using hr)

theorem rowsOf_tgt {g : Gen} {lab : List Height → Except CoreError FrameLabel} :
    ∀ (es : List Edge) (rs : List LabelRule), rowsOf g lab es = .ok rs → ∀ r ∈ rs, r.tgt = g
  | [], rs, h, r, hr => by
    simp only [rowsOf, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hr
  | e :: es, rs, h, r, hr => by
    simp only [rowsOf] at h
    obtain ⟨rest, hrest, h⟩ := bind_ok.mp h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact rowsOf_tgt es rest hrest r hr
    · obtain ⟨lu, -, h⟩ := bind_ok.mp h
      obtain ⟨lv, -, h⟩ := bind_ok.mp h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · exact rowsOf_tgt es rest hrest r hr

/-- What compiling a cell does with label rows. -/
theorem compileCell_rows {sig : Signature} {g : Gen} {n : Nat} {s t : Diag n} {inv : Bool}
    {e : GenEntry} {rows : List LabelRule} {d : Diag (n + 1)}
    (h : compileCell sig g n s t inv = .ok (e, rows, d)) : ∃ rs,
      (∀ r ∈ rs, r.tgt = g) ∧ addRows [] (rs ++ cancelRows sig g e.ports inv) = .ok rows ∧
      e.gen = g ∧ e.invertible = inv := by
  unfold compileCell at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals try (cases h; done)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨_, ?_, ‹addRows [] _ = .ok _›, rfl, rfl⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact rowsOf_tgt _ _ (liftE_ok' ‹liftE _ (rowsOf g (LabTable.get _ .source) _) = _›) r hr
  · exact rowsOf_tgt _ _ (liftE_ok' ‹liftE _ (rowsOf g (LabTable.get _ .target) _) = _›) r hr

end Rows

/-! ## Compilation keeps rows of earlier targets -/

section Compile

theorem cancelRows_tgt {sig : Signature} {g : Gen} {ports : List (FrameLabel × Gen)} {inv : Bool} :
    ∀ r ∈ cancelRows sig g ports inv, r.tgt = g := by
  intro r hr
  unfold cancelRows at hr
  rcases List.mem_append.mp hr with hr | hr
  · split at hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl
      · simp only [List.mem_singleton] at hr; subst hr; rfl
    · simp at hr
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl

theorem compileDecl_rules {sig : Signature} {i : Nat} {decl : GenDecl} {sig' : Signature}
    {dg : Option (Σ n, Diag n)} (h : compileDecl sig i decl = .ok (sig', dg))
    (hs : ∀ r ∈ sig.rules, r.tgt.id < i) : ∀ r ∈ sig'.rules, r.tgt.id < i + 1 := by
  rcases compileDecl_inv h with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨n, _, _, e, rows, _, -, -, hc, rfl, -⟩
  · exact fun r hr => Nat.lt_succ_of_lt (hs r hr)
  · exact fun r hr => Nat.lt_succ_of_lt (hs r hr)
  · obtain ⟨rs, hrs, hadd, -, -⟩ := compileCell_rows hc
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact Nat.lt_succ_of_lt (hs r hr)
    rcases addRows_mem _ _ _ hadd r hr with hr | hr
    · simp at hr
    have : r.tgt = ⟨i, n + 1⟩ := by
      rcases List.mem_append.mp hr with hr | hr
      · exact hrs r hr
      · exact cancelRows_tgt r hr
    rw [this]; exact Nat.lt_succ_self _

theorem compileAux_inv : ∀ (ds : List GenDecl) (sig : Signature)
    (diags : List (Option (Σ n, Diag n))) (i : Nat) (c : Compiled),
    (∀ e ∈ sig.gens, e.gen.id < i) → (∀ r ∈ sig.rules, r.tgt.id < i) →
    compileAux sig diags i ds = .ok c →
    ∃ rest, c.diags = diags ++ rest ∧ ∀ j dg, rest[j]? = some dg → ∃ decl sig₀ sig₁,
      ds[j]? = some decl ∧ compileDecl sig₀ (i + j) decl = .ok (sig₁, dg) ∧
      (∀ e ∈ sig₀.gens, e.gen.id < i + j) ∧ (∀ r ∈ sig₀.rules, r.tgt.id < i + j) ∧
      SigExt sig₁ c.sig
  | [], sig, diags, i, c, _, _, h => by
    simp only [compileAux, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, fun j dg h => by simp at h⟩
  | d :: ds, sig, diags, i, c, hs, hr, h => by
    unfold compileAux at h
    split at h
    · rename_i sig' dg hd
      obtain ⟨rest, hc, hj⟩ := compileAux_inv ds sig' (diags ++ [dg]) (i + 1) c
        (compileDecl_ids hd hs) (compileDecl_rules hd hr) h
      refine ⟨dg :: rest, by simp [hc], ?_⟩
      intro j dg' hj'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
        subst hj'
        exact ⟨d, sig, sig', rfl, hd, by simpa using hs, by simpa using hr,
          (compileAux_spec ds sig' _ _ c h).1⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj'
        obtain ⟨decl, s₀, s₁, h1, h2, h3, h4, h5⟩ := hj j dg' hj'
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact ⟨decl, s₀, s₁, by simpa using h1, h2, h3, h4, h5⟩
    · cases h

/-- **What compilation records about a positive-dimensional cone**, with the rows: it is compiled
against a signature whose generators and row targets are earlier ones. -/
theorem coneOf_compiled {P : CheckedPres} {g : Gen} {n : Nat} {cg : Diag (n + 1)}
    (h : coneOf P g = some ⟨n + 1, cg⟩) : ∃ s t e rows sig₀,
      compileCell sig₀ g n s t e.invertible = .ok (e, rows, cg) ∧
      SigExt { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows } P.sig ∧
      (∀ e ∈ sig₀.gens, e.gen ≠ g) ∧ (∀ r ∈ sig₀.rules, r.tgt ≠ g) := by
  unfold coneOf at h
  split at h
  · rename_i c hgc
    split at h
    · obtain rfl := Option.some.inj h
      have hv := P.valid
      unfold Presentation.compile at hv
      rcases hc : compileAux { gens := [] } [] 0 P.pres.gens with e | c
      · rw [hc] at hv; cases hv
      rw [hc] at hv
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
      obtain ⟨hsig, hd⟩ := hv
      obtain ⟨rest, hcd, hj⟩ := compileAux_inv _ _ _ _ c (by simp) (by simp) hc
      rw [← hd, hcd, List.nil_append] at hgc
      obtain ⟨decl, sig₀, sig₁, -, hdecl, hfr, hfr', hext⟩ := hj g.id _ hgc
      rw [Nat.zero_add] at hdecl hfr hfr'
      rcases compileDecl_inv hdecl with ⟨-, -, -, h0⟩ | ⟨-, -, h0⟩ |
          ⟨n', s, t, e, rows, d, -, -, hcc, rfl, h0⟩
      · simp at h0
      · cases h0
      · obtain ⟨hn, h1⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h0)
        obtain rfl : n = n' := by omega
        obtain rfl := eq_of_heq h1
        have hg : (⟨g.id, n + 1⟩ : Gen) = g := by cases g; simp_all
        rw [hg] at hcc
        rw [← compileCell_invertible hcc] at hcc
        refine ⟨s, t, e, rows, sig₀, hcc, hsig ▸ hext, fun e he hge => ?_, fun r hr hrg => ?_⟩
        · exact absurd (hfr e he) (by rw [hge]; exact Nat.lt_irrefl _)
        · exact absurd (hfr' r hr) (by rw [hrg]; exact Nat.lt_irrefl _)
    · cases h
  · cases h

end Compile

/-! ## The row -/

/-- **A cancellation step keeps the label of the incidence before it**: for an invertible
generator `g` with an atomic cone, an incidence `a → g` with a valid label `l`, followed by the
cancellation step `g → g⁰`, is labelled `l`. -/
theorem coneOf_cancelRow {P : CheckedPres} {g : Gen} {n : Nat} {cg : Diag (n + 1)}
    (h : coneOf P g = some ⟨n + 1, cg⟩) (hinv : isInvertible P.sig g = true) {a : Gen}
    {l : FrameLabel} (hl : checkLabel P.sig a g (some l) = .ok ()) :
    P.sig.compose? (some l) g none g = some (some l) := by
  obtain ⟨s, t, e, rows, sig₀, hc, hext, hfr, hfr'⟩ := coneOf_compiled h
  obtain ⟨rs, -, hadd, heg, -⟩ := compileCell_rows hc
  set sig' : Signature := { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows }
  have hf' : sig'.find? g = some e := by
    unfold Signature.find?
    rw [List.find?_append]
    have : sig₀.gens.find? (fun e => e.gen == g) = none := by
      rw [List.find?_eq_none]
      intro x hx; simpa using hfr x hx
    simp [this, heg]
  have hf := find?_ext hext hf'
  have hie : e.invertible = true := by
    unfold isInvertible at hinv; rw [hf] at hinv; simpa using hinv
  -- the label is a port of `g`
  obtain ⟨a', hport⟩ : ∃ a', (l, a') ∈ e.ports := by
    unfold checkLabel at hl
    obtain ⟨e', he', hl⟩ := bind_ok.mp hl
    have : e' = e := by
      unfold findGen at he'; rw [hf] at he'; exact (Except.ok.inj he').symm
    subst this
    split at hl
    · simp [raise] at hl
    simp only at hl
    split at hl
    · simp [raise] at hl
    split at hl
    · simp [raise] at hl
    split at hl
    · simp [raise] at hl
    split at hl
    · simp [raise] at hl
    split at hl
    · rename_i p g' hp
      have hm := List.mem_of_find?_eq_some hp
      have hq : p = l := by simpa using List.find?_some hp
      exact ⟨g', by rw [← hq]; exact hm⟩
    · simp [raise] at hl
  -- the row is in the compiled rows
  have hrow : (⟨some l, g, none, g, some l⟩ : LabelRule) ∈ cancelRows sig₀ g e.ports e.invertible := by
    unfold cancelRows
    rw [hie]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(l, a'), hport, rfl⟩))
  rw [hie] at hadd hrow
  obtain ⟨r', hr', hres⟩ := addRows_find [] _ rows hadd (by simp) _
    (List.mem_append_right _ (List.mem_append_right _ hrow))
  apply compose?_ext hext
  unfold Signature.compose?
  have h0 : sig₀.rules.find? (rowKey ⟨some l, g, none, g, some l⟩) = none := by
    rw [List.find?_eq_none]
    intro x hx hk
    simp only [rowKey, Bool.and_eq_true, beq_iff_eq] at hk
    exact hfr' x hx hk.2
  show ((sig₀.rules ++ rows).find? (rowKey ⟨some l, g, none, g, some l⟩)).map LabelRule.result = _
  rw [List.find?_append, h0, Option.none_or, hr']
  simp [hres]

end Diagram.Typing
