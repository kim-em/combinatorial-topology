module

public import Diagram.Typing.DecWhisker

/-!
# Diagram.Typing.RewMap — splicing and dense bodies commute with a map on rewrites

A map `ρ` on the rewrites of one level acts on cospans (`cmap`), cone bodies (`bmap`) and
sparse rewrites of the next level, keeping cone indices (`liftR`). Splicing (`spliceFwd_map`,
`spliceBwd_map`) and the dense bodies (`sparseToDense_map`) commute with it. This is how
`Rew.shift` acts at the levels above the one it shifts.
-/

@[expose] public section

namespace Diagram.Typing

open Diagram.Core Diagram.Theory.Shape Diagram.Internal

variable {R : Type}

/-- A map on rewrites, on cospans. -/
def cmap (ρ : R → R) (c : Cospan R) : Cospan R := ⟨ρ c.fwd, ρ c.bwd⟩

/-- A map on rewrites, on cone bodies. -/
def bmap (ρ : R → R) (b : ConeBody R) : ConeBody R :=
  { source := b.source.map (cmap ρ), target := cmap ρ b.target, reg := b.reg.map ρ,
    sing := b.sing.map ρ }

/-- A map on rewrites, on sparse rewrites of the next level (indices kept). -/
def liftR (ρ : R → R) (cones : List (Cone R)) : List (Cone R) :=
  cones.map fun c => ⟨c.index, bmap ρ c.body⟩

theorem cmap_id (c : Cospan R) : cmap (fun r => r) c = c := rfl

theorem liftR_cons (ρ : R → R) (c : Cone R) (cones : List (Cone R)) :
    liftR ρ (c :: cones) = ⟨c.index, bmap ρ c.body⟩ :: liftR ρ cones := rfl

theorem map_cmap_id (l : List (Cospan R)) : l.map (cmap fun r => r) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, ih]; rfl

theorem liftR_id (cones : List (Cone R)) : liftR (fun r : R => r) cones = cones := by
  have hc := @map_cmap_id R
  induction cones with
  | nil => rfl
  | cons c cs ih =>
    rw [liftR_cons, ih]
    obtain ⟨i, ⟨s, t, r, g⟩⟩ := c
    simp only [bmap, hc, List.map_id_fun', id_eq]
    rfl

section Splice

variable {D : Type} (o : LevelOps D R) (ρ : R → R)

theorem take_map_eq {l : List (Cospan R)} {k : Nat} {s : List (Cospan R)} (h : l.take k = s) :
    (l.map (cmap ρ)).take k = s.map (cmap ρ) := by
  rw [← List.map_take, h]

theorem spliceFwd_map : ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceFwd o pos cones cs = .ok cs' →
      spliceFwd o pos (liftR ρ cones) (cs.map (cmap ρ)) = .ok (cs'.map (cmap ρ))
  | [], pos, cs, cs', h => by
    simp only [spliceFwd, Except.ok.injEq] at h ⊢; rw [h]; rfl
  | c :: cones, pos, cs, cs', h => by
    simp only [spliceFwd] at h
    rw [liftR_cons]
    simp only [spliceFwd]
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h ⊢
    have hsl : (bmap ρ c.body).source.length = c.body.source.length := by simp [bmap]
    rw [hsl]
    by_cases h2 : cs.length < c.index - pos + c.body.source.length
    · simp [h2, raise] at h
    simp only [h2, ↓reduceIte] at h
    simp only [List.length_map, h2, ↓reduceIte]
    by_cases h3 : (cs.drop (c.index - pos)).take c.body.source.length ≠ c.body.source
    · simp [h3, raise] at h
    simp only [h3, ↓reduceIte] at h
    have h3e : (cs.drop (c.index - pos)).take c.body.source.length = c.body.source := by
      simpa using h3
    have h3' : ¬ ((cs.map (cmap ρ)).drop (c.index - pos)).take c.body.source.length ≠
        (bmap ρ c.body).source := by
      rw [← List.map_drop, ← List.map_take, h3e]
      simp [bmap]
    simp only [h3', ↓reduceIte]
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := spliceFwd_map cones _ _ _ htl
    rw [← List.map_drop, ← List.map_drop, this]
    simp [bind, Except.bind, pure, Except.pure, List.map_take, bmap]

theorem spliceBwd_map : ∀ (cones : List (Cone R)) (pos : Nat) (cs cs' : List (Cospan R)),
    spliceBwd o pos cones cs = .ok cs' →
      spliceBwd o pos (liftR ρ cones) (cs.map (cmap ρ)) = .ok (cs'.map (cmap ρ))
  | [], pos, cs, cs', h => by
    simp only [spliceBwd, Except.ok.injEq] at h ⊢; rw [h]; rfl
  | c :: cones, pos, cs, cs', h => by
    simp only [spliceBwd] at h
    rw [liftR_cons]
    simp only [spliceBwd]
    by_cases h1 : c.index < pos
    · simp [h1, raise] at h
    simp only [h1, ↓reduceIte] at h ⊢
    have hsl : (bmap ρ c.body).source.length = c.body.source.length := by simp [bmap]
    rw [hsl, ← List.map_drop]
    rcases hdr : cs.drop (c.index - pos) with _ | ⟨t, rest⟩
    · rw [hdr] at h; simp [raise] at h
    rw [hdr] at h
    simp only [List.map_cons] at h ⊢
    by_cases h3 : cs.length < c.index - pos + 1 ∨ t ≠ c.body.target
    · simp [h3, raise] at h
    have hl : ¬ cs.length < c.index - pos + 1 := fun hl => h3 (Or.inl hl)
    have e : t = c.body.target := by
      by_contra hne; exact h3 (Or.inr hne)
    have h3' : ¬ ((cs.map (cmap ρ)).length < c.index - pos + 1 ∨
        cmap ρ t ≠ (bmap ρ c.body).target) := by
      rintro (hl' | hne)
      · simp only [List.length_map] at hl'; exact hl hl'
      · exact hne (by rw [e]; rfl)
    simp only [h3, h3', ↓reduceIte] at h ⊢
    obtain ⟨tl, htl, h⟩ := bind_ok.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := spliceBwd_map cones _ _ _ htl
    rw [this]
    simp [bind, Except.bind, pure, Except.pure, List.map_take, bmap]

end Splice

section Segs

variable (ρ : R → R)

/-- A map on rewrites, on segments. -/
def smap : Seg R → Seg R
  | .keep => .keep
  | .cone b => .cone (bmap ρ b)

theorem segsOf_map : ∀ (cones : List (Cone R)) (pos k : Nat),
    segsOf pos k (liftR ρ cones) = (segsOf pos k cones).map (List.map (smap ρ))
  | [], pos, k => by
    simp only [liftR, List.map_nil, segsOf]
    split <;> simp [smap]
  | c :: cones, pos, k => by
    rw [liftR_cons]
    simp only [segsOf]
    have hsl : (bmap ρ c.body).source.length = c.body.source.length := by simp [bmap]
    rw [hsl]
    split
    · rw [segsOf_map cones]
      simp [Option.map_map, Function.comp_def, smap]
    · rfl

theorem idBody_map (idR : R) (hid : ρ idR = idR) (c : Cospan R) :
    bmap ρ (idBody idR c) = idBody idR (cmap ρ c) := by
  simp [bmap, idBody, cmap, hid]

theorem expandSegs_map (idR : R) (hid : ρ idR = idR) : ∀ (dom : List (Cospan R)) (s : List (Seg R)),
    expandSegs idR (dom.map (cmap ρ)) (s.map (smap ρ)) = (expandSegs idR dom s).map (bmap ρ)
  | _, [] => rfl
  | c :: dom, .keep :: s => by
    simp only [List.map_cons, smap, expandSegs, idBody_map ρ idR hid, expandSegs_map idR hid dom s]
  | [], .keep :: s => by
    simp only [List.map_cons, List.map_nil, smap, expandSegs]
    exact expandSegs_map idR hid [] s
  | dom, .cone b :: s => by
    simp only [List.map_cons, smap, expandSegs]
    have hsl : (bmap ρ b).source.length = b.source.length := by simp [bmap]
    rw [hsl, ← List.map_drop, expandSegs_map idR hid _ s]

theorem sparseToDense_map (idR : R) (hid : ρ idR = idR) {dom : List (Cospan R)}
    {cones : List (Cone R)} {bs : List (ConeBody R)} (h : sparseToDense idR dom cones = some bs) :
    sparseToDense idR (dom.map (cmap ρ)) (liftR ρ cones) = some (bs.map (bmap ρ)) := by
  unfold sparseToDense at h ⊢
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.length_map, segsOf_map, hs]
  simp only [Option.map_some, expandSegs_map ρ idR hid]

theorem bodiesMap_map : ∀ (t : Nat) (bs : List (ConeBody R)),
    bodiesMap t (bs.map (bmap ρ)) = bodiesMap t bs
  | _, [] => rfl
  | t, b :: bs => by
    simp only [List.map_cons, bodiesMap, bodiesMap_map (t + 1) bs]
    simp [bmap]

theorem flatMap_source_map (bs : List (ConeBody R)) :
    ((bs.map (bmap ρ)).flatMap ConeBody.source).length = (bs.flatMap ConeBody.source).length := by
  rw [← length_bodiesMap, bodiesMap_map, length_bodiesMap]

theorem denseMap_map (bs : List (ConeBody R)) :
    denseMap (bs.map (bmap ρ)) = fun j => Fin.cast (List.length_map _).symm
      (denseMap bs (Fin.cast (flatMap_source_map ρ bs) j)) := by
  funext j
  apply Fin.ext
  simp only [denseMap, Fin.val_cast]
  exact List.getElem_of_eq (bodiesMap_map ρ 0 bs) _

theorem getD_map_def {α : Type} (f : α → α) (l : List α) (j : Nat) (a : α) (ha : f a = a) :
    (l.map f).getD j a = f (l.getD j a) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [ha]

theorem flatMap_sing_map (bs : List (ConeBody R)) :
    (bs.map (bmap ρ)).flatMap ConeBody.sing = (bs.flatMap ConeBody.sing).map ρ := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, ih, bmap]

end Segs

end Diagram.Typing
