module

public import Diagram.Typing.Typed

/-!
# Diagram.Typing.ConeSpec — what compilation records about an atomic cone

The general theorem that atomic cones are typed reads the shape of the compiled cones off
`CheckedPres.valid`. `cones_spec` gives, for each recorded cone, its declaration and the
earlier signature it was compiled against, which the final one extends (`SigExt`).
`compileDecl_inv` and `compileCell_inv` invert one compilation step.

The cone of a positive-dimensional generator (`coneOf_shape`) is the one-cospan diagram whose
legs are `coneOver` the declared source and target. The generator labels exactly one of its
points: the centre, positively oriented. Slicing, points and labels do not read the signature
(`slices_sig`, `points_sig`, `labelAt_sig`), so this holds over the final signature as well.
Every point of a code is an exploded point, with its label as the cell (`ipoints_of_points`).
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Internal

/-- `sig₁` extends `sig₀`: generators and label rules are only appended. -/
def SigExt (sig₀ sig₁ : Signature) : Prop := sig₀.gens <+: sig₁.gens ∧ sig₀.rules <+: sig₁.rules

/-- What compiling one declaration does: a point, a relation, or a cell with its atomic cone. -/
theorem compileDecl_inv {sig : Signature} {i : Nat} {decl : GenDecl} {sig' : Signature}
    {dg : Option (Σ n, Diag n)} (h : compileDecl sig i decl = .ok (sig', dg)) :
    (decl.bdry = none ∧ decl.kind = .cell ∧ sig' = { sig with gens := sig.gens ++ [{ gen := ⟨i, 0⟩ }] } ∧
        dg = some ⟨0, Diag.point ⟨⟨i, 0⟩, .pos⟩⟩) ∨
      (decl.kind = .relation ∧ sig' = sig ∧ dg = none) ∨
      ∃ n s t e rows d, decl.bdry = some ⟨n, s, t⟩ ∧ decl.kind = .cell ∧
        compileCell sig ⟨i, n + 1⟩ n s t decl.invertible = .ok (e, rows, d) ∧
        sig' = { gens := sig.gens ++ [e], rules := sig.rules ++ rows } ∧ dg = some ⟨n + 1, d⟩ := by
  unfold compileDecl at h
  split at h
  · rename_i hb
    split at h <;> rename_i hk <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact Or.inl ⟨hb, hk, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hk, rfl, rfl⟩)
  · rename_i n s t hb
    simp only [bind, Except.bind] at h
    repeat' (split at h)
    all_goals try (cases h; done)
    · rename_i _ hk
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨hk, rfl, rfl⟩)
    · rename_i _ hk _ v hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨n, s, t, v.1, v.2.1, v.2.2, hb, hk, hc, rfl, rfl⟩)

theorem SigExt.refl (sig : Signature) : SigExt sig sig := ⟨List.prefix_rfl, List.prefix_rfl⟩

theorem SigExt.trans {a b c : Signature} (h₁ : SigExt a b) (h₂ : SigExt b c) : SigExt a c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem compileDecl_ext {sig : Signature} {i : Nat} {decl : GenDecl} {sig' : Signature}
    {dg : Option (Σ n, Diag n)} (h : compileDecl sig i decl = .ok (sig', dg)) : SigExt sig sig' := by
  rcases compileDecl_inv h with ⟨-, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, -, -, -, rfl, -⟩
  · exact ⟨List.prefix_append _ _, List.prefix_rfl⟩
  · exact SigExt.refl _
  · exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩

/-- Compilation extends the signature and records each declaration's cone in order. -/
theorem compileAux_spec : ∀ (ds : List GenDecl) (sig : Signature) (diags : List (Option (Σ n, Diag n)))
    (i : Nat) (c : Compiled), compileAux sig diags i ds = .ok c →
    SigExt sig c.sig ∧ ∃ rest, c.diags = diags ++ rest ∧ rest.length = ds.length ∧
      ∀ j dg, rest[j]? = some dg → ∃ decl sig₀ sig₁, ds[j]? = some decl ∧
        compileDecl sig₀ (i + j) decl = .ok (sig₁, dg) ∧ SigExt sig₁ c.sig
  | [], sig, diags, i, c, h => by
    simp only [compileAux, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨SigExt.refl _, [], by simp, rfl, fun j dg h => by simp at h⟩
  | d :: ds, sig, diags, i, c, h => by
    unfold compileAux at h
    split at h
    · rename_i sig' dg hd
      obtain ⟨hext, rest, hc, hlen, hj⟩ := compileAux_spec ds sig' (diags ++ [dg]) (i + 1) c h
      refine ⟨(compileDecl_ext hd).trans hext, dg :: rest, by simp [hc], by simp [hlen], ?_⟩
      intro j dg' hj'
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
        subst hj'
        exact ⟨d, sig, sig', rfl, hd, hext⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj'
        obtain ⟨decl, s₀, s₁, h1, h2, h3⟩ := hj j dg' hj'
        exact ⟨decl, s₀, s₁, by simpa using h1, by rw [show i + (j + 1) = i + 1 + j by omega]; exact h2, h3⟩
    · cases h

/-- **What compilation records about a cone**: the declaration it comes from, compiled against
an earlier signature that the final one extends. -/
theorem cones_spec (P : CheckedPres) {i : Nat} {dg : Option (Σ n, Diag n)}
    (h : P.cones[i]? = some dg) : ∃ decl sig₀ sig₁, P.pres.gens[i]? = some decl ∧
      compileDecl sig₀ i decl = .ok (sig₁, dg) ∧ SigExt sig₁ P.sig := by
  have hv := P.valid
  unfold Presentation.compile at hv
  rcases hc : compileAux { gens := [] } [] 0 P.pres.gens with e | c
  · rw [hc] at hv; cases hv
  rw [hc] at hv
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
  obtain ⟨hs, hd⟩ := hv
  obtain ⟨-, rest, hcd, -, hj⟩ := compileAux_spec _ _ _ _ c hc
  rw [← hd, hcd, List.nil_append] at h
  obtain ⟨decl, s₀, s₁, h1, h2, h3⟩ := hj i dg h
  exact ⟨decl, s₀, s₁, h1, by simpa using h2, hs ▸ h3⟩

theorem liftE_ok {α : Type} {k : CoreError → PresErrorKind} {x : Except CoreError α} {a : α}
    (h : liftE k x = .ok a) : x = .ok a := by
  cases x <;> simp [liftE] at h ⊢; exact h

/-- What compiling a cell checks about its atomic cone. -/
theorem compileCell_inv {sig : Signature} {g : Gen} {n : Nat} {s t : Diag n} {inv : Bool}
    {e : GenEntry} {rows : List LabelRule} {d : Diag (n + 1)}
    (h : compileCell sig g n s t inv = .ok (e, rows, d)) :
    let sig' : Signature := { gens := sig.gens ++ [e], rules := sig.rules ++ rows }
    e.gen = g ∧ (∃ ls lt fwd bwd, coneOver g ls sig n s [] = .ok fwd ∧
        coneOver g lt sig n t [] = .ok bwd ∧ d = Diag.mk s [⟨fwd, bwd⟩]) ∧
      d.check sig' = .ok () ∧ d.tgt sig' = .ok t ∧
      ∃ pts p, Diagram.Internal.points sig' (n + 1) d = .ok pts ∧
        pts.filter (·.cell.gen == g) = [p] ∧ p.coord = center (n + 1) ∧ p.cell.ori = .pos := by
  unfold compileCell at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals try (cases h; done)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rename_i hcheck _ _ _ htgt hne _ _ hpts _ _ hfil hcen
  refine ⟨rfl, ⟨_, _, _, _, liftE_ok ‹liftE _ (coneOver g _ sig n s []) = _›,
    liftE_ok ‹liftE _ (coneOver g _ sig n t []) = _›, rfl⟩, ?_, ?_, _, _, liftE_ok hpts, hfil, hcen⟩
  · cases h' : Diag.check _ (s.mk _) with
    | error => rw [h'] at hcheck; cases hcheck
    | ok u => rfl
  · rw [htgt]; exact congrArg _ (not_not.mp hne)

/-- Compiling a cell copies the declaration's invertibility flag into its entry. -/
theorem compileCell_invertible {sig : Signature} {g : Gen} {n : Nat} {s t : Diag n} {inv : Bool}
    {e : GenEntry} {rows : List LabelRule} {d : Diag (n + 1)}
    (h : compileCell sig g n s t inv = .ok (e, rows, d)) : e.invertible = inv := by
  unfold compileCell at h
  simp only [bind, Except.bind] at h
  repeat' (split at h)
  all_goals try (cases h; done)
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  rfl

/-- **The atomic cone of a positive-dimensional generator is a compiled cell.** -/
theorem coneOf_succ {P : CheckedPres} {g : Gen} {n : Nat} {cg : Diag (n + 1)}
    (h : coneOf P g = some ⟨n + 1, cg⟩) : ∃ s t e rows sig₀,
      compileCell sig₀ g n s t e.invertible = .ok (e, rows, cg) ∧
        SigExt { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows } P.sig := by
  unfold coneOf at h
  split at h
  · rename_i c hgc
    split at h
    · rename_i hdim
      obtain rfl := Option.some.inj h
      obtain ⟨decl, s₀, s₁, -, hd, hext⟩ := cones_spec P hgc
      rcases compileDecl_inv hd with ⟨-, -, -, h0⟩ | ⟨-, -, h0⟩ | ⟨n', s, t, e, rows, d, -, -, hc, rfl, h0⟩
      · simp at h0
      · cases h0
      · obtain ⟨hn, h1⟩ := Sigma.mk.inj_iff.mp (Option.some.inj h0)
        obtain rfl : n = n' := by omega
        obtain rfl := eq_of_heq h1
        have hg : (⟨g.id, n + 1⟩ : Gen) = g := by cases g; simp_all
        rw [hg] at hc
        rw [← compileCell_invertible hc] at hc
        exact ⟨s, t, e, rows, s₀, hc, hext⟩
    · cases h
  · cases h

section SigFree
variable {D R : Type}

theorem spliceFwd_congr {o o' : LevelOps D R} (hd : o.dim = o'.dim) :
    spliceFwd o = spliceFwd o' := by
  have hr : o.decR = o'.decR := Subsingleton.elim _ _
  funext pos cones cs
  induction cones generalizing pos cs with
  | nil => rfl
  | cons c cones ih => simp only [spliceFwd, hd, ih]; congr

theorem spliceBwd_congr {o o' : LevelOps D R} (hd : o.dim = o'.dim) :
    spliceBwd o = spliceBwd o' := by
  have hr : o.decR = o'.decR := Subsingleton.elim _ _
  funext pos cones cs
  induction cones generalizing pos cs with
  | nil => rfl
  | cons c cones ih => simp only [spliceBwd, hd, ih]; congr; funext t rest; congr

theorem slicesAux_congr {o o' : LevelOps D R} (hf : o.fwd = o'.fwd) (hb : o.bwd = o'.bwd) :
    slicesAux o = slicesAux o' := by
  funext r cs
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih => simp only [slicesAux, hf, hb, ih]

end SigFree

/-- Rewriting does not read the signature. -/
theorem ops_fwd_bwd (sig sig' : Signature) : ∀ n, (ops sig n).dim = (ops sig' n).dim ∧
    (ops sig n).fwd = (ops sig' n).fwd ∧ (ops sig n).bwd = (ops sig' n).bwd
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨hd, -, -⟩ := ops_fwd_bwd sig sig' n
    refine ⟨by simp only [ops, succOps, hd], ?_, ?_⟩
    · show (fun cones d => _) = (fun cones d => _)
      simp only [ops, succOps, spliceFwd_congr hd]; rfl
    · simp only [ops, succOps, spliceBwd_congr hd]; rfl

/-- **Slicing does not read the signature.** -/
theorem slices_sig (sig sig' : Signature) {n : Nat} (d : Diag (n + 1)) :
    Diag.slices sig d = Diag.slices sig' d := by
  obtain ⟨-, hf, hb⟩ := ops_fwd_bwd sig sig' n
  unfold Diag.slices
  rw [slicesAux_congr hf hb]

/-- The exploded points of each slice, prefixed by its height. -/
theorem prefixPoints_mem {D : Type} {f : D → Except CoreError (List Pt)} :
    ∀ (xs : List D) (k : Nat) {pts : List Pt}, prefixPoints f k xs = .ok pts →
      ∀ i (hi : i < xs.length), ∃ a, f xs[i] = .ok a ∧
        ∀ q ∈ a, (⟨Height.ofNat (k + i) :: q.coord, q.cell⟩ : Pt) ∈ pts
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, k, pts, h, i, hi => by
    simp only [prefixPoints, bind, Except.bind] at h
    rcases hx : f x with e | a
    · rw [hx] at h; cases h
    rw [hx] at h
    rcases hr : prefixPoints f (k + 1) xs with e | b
    · rw [hr] at h; cases h
    rw [hr] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases i with
    | zero =>
      refine ⟨a, hx, fun q hq => List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
    | succ i =>
      obtain ⟨a', ha', hm⟩ := prefixPoints_mem xs (k + 1) hr i (by simpa using hi)
      refine ⟨a', ha', fun q hq => List.mem_append_right _ ?_⟩
      have := hm q hq
      rwa [show k + 1 + i = k + (i + 1) by omega] at this

/-- Every point of a code is an exploded point, with its label as the cell. -/
theorem ipoints_of_points (sig : Signature) : ∀ (n : Nat) {d : Diag n} {pts : List Pt},
    Diagram.Internal.points sig n d = .ok pts → ∀ c ∈ Diagram.Typing.points sig n d,
      ∃ q ∈ pts, q.coord = c ∧ labelAt sig n d c = some q.cell
  | 0, d, pts, h, c, hc => by
    simp only [Diagram.Internal.points, pure, Except.pure, Except.ok.injEq] at h
    simp only [Diagram.Typing.points, List.mem_singleton] at hc
    subst h hc
    exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
  | n + 1, d, pts, h, c, hc => by
    simp only [Diagram.Internal.points, bind, Except.bind] at h
    rcases hs : Diag.slices sig d with e | sl
    · rw [hs] at h; cases h
    rw [hs] at h
    simp only [Diagram.Typing.points, hs, List.mem_flatMap, List.mem_map, Prod.exists,
      List.mem_zipIdx_iff_getElem?] at hc
    obtain ⟨s, i, hsi, p, hp, rfl⟩ := hc
    have hi : i < sl.length := by
      rcases Nat.lt_or_ge i sl.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hsi; cases hsi
    have hsl : sl[i] = s := by rw [List.getElem?_eq_getElem hi] at hsi; exact Option.some.inj hsi
    obtain ⟨a, ha, hm⟩ := prefixPoints_mem sl 0 h i hi
    rw [hsl] at ha
    obtain ⟨q, hq, hqc, hql⟩ := ipoints_of_points sig n ha p hp
    refine ⟨_, by simpa using hm q hq, by simp [hqc], ?_⟩
    simp only [labelAt, sliceAt, hs, Height.toNat_ofNat, hsi, Option.bind_some, hql]

theorem points_sig (sig sig' : Signature) : ∀ (n : Nat) (d : Diag n),
    Diagram.Typing.points sig n d = Diagram.Typing.points sig' n d
  | 0, _ => rfl
  | n + 1, d => by
    simp only [Diagram.Typing.points, slices_sig sig sig' d, points_sig sig sig' n]

theorem labelAt_sig (sig sig' : Signature) : ∀ (n : Nat) (d : Diag n) (c : List Height),
    labelAt sig n d c = labelAt sig' n d c
  | 0, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | n + 1, _, [] => rfl
  | n + 1, d, h :: c => by
    simp only [labelAt, sliceAt, slices_sig sig sig' d, labelAt_sig sig sig' n]

/-- **The shape of an atomic cone**: the one-cospan diagram whose legs are the cones over the
declared source and target, with exactly one point labelled by the generator, at the centre and
positively oriented. -/
theorem coneOf_shape {P : CheckedPres} {g : Gen} {n : Nat} {cg : Diag (n + 1)}
    (h : coneOf P g = some ⟨n + 1, cg⟩) :
    (∃ s t ls lt fwd bwd sig₀, coneOver g ls sig₀ n s [] = .ok fwd ∧
        coneOver g lt sig₀ n t [] = .ok bwd ∧ cg = Diag.mk s [⟨fwd, bwd⟩]) ∧
      ∀ c ∈ Diagram.Typing.points P.sig (n + 1) cg, ∀ x,
        labelAt P.sig (n + 1) cg c = some x → x.gen = g → c = center (n + 1) ∧ x.ori = .pos := by
  obtain ⟨s, t, e, rows, sig₀, hc, -⟩ := coneOf_succ h
  obtain ⟨-, ⟨ls, lt, fwd, bwd, hf, hb, hcg⟩, -, -, pts, p, hpts, hfil, hcen, hori⟩ :=
    compileCell_inv hc
  refine ⟨⟨s, t, ls, lt, fwd, bwd, sig₀, hf, hb, hcg⟩, fun c hc' x hx hxg => ?_⟩
  rw [points_sig P.sig { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows }] at hc'
  rw [labelAt_sig P.sig { gens := sig₀.gens ++ [e], rules := sig₀.rules ++ rows }] at hx
  obtain ⟨q, hq, rfl, hql⟩ := ipoints_of_points _ (n + 1) hpts c hc'
  obtain rfl : q.cell = x := Option.some.inj (hql.symm.trans hx)
  have hmem : q ∈ pts.filter (·.cell.gen == g) := List.mem_filter.mpr ⟨hq, by simp [hxg]⟩
  rw [hfil, List.mem_singleton] at hmem
  subst hmem
  exact ⟨hcen, hori⟩

end Diagram.Typing
