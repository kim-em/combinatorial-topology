module

public import FCT.ManifoldDiagram.TangleSphere
public import FCT.Tangle.TorusMovieTangle
public import FCT.Tangle.TorusSaddleTangle
public import FCT.Tangle.ConeNormal

/-!
# The torus movie is a tangle truss (MD arXiv:2208.13758, Defn. 3.1.22)

* **`Torus.isNormal_movie`**: the torus movie (Wei's thesis Ex 4.33) is normal, by the cut-change
  criterion for movie slabs (`Torus.isNormal_slab`): the lengths of its planar pictures alternate
  in parity along the time diagram, and every planar picture is made of marked intervals of
  alternating parity.  The padded saddles add the cup and the cap to the planar pictures of the
  saddles (`Torus.allLabels_padSlab`, `Torus.parity_padSlab`).
* **`Torus.isTangleTruss_movie`**: the torus movie is a `2`-tangle `3`-truss (MD Defn. 3.1.22),
  from `Torus.isTangle_movie` (Wei) by `LSTower.IsTangle.isTangleTruss`.  The marked cells of
  every normalised neighbourhood other than the cone point are a sphere of the right dimension:
  empty on the sheets, `S⁰` on the folds and arcs, a circle at the apices of the birth, the death
  and the two saddles.
* `Torus.isTangleTruss_birth`, `_death`, `_splitSaddle`, `_mergeSaddle` (the four critical
  cones are normal), and `Torus.isTangleTruss_nf_cupFold`, `_nf_capFold` (the folds are not
  normal; their normal forms are tangle trusses).
* `Torus.isCombMDiag_tstr_movie`: MD Thm. 3.1.32 for the movie itself, not only its normal form
  (`Torus.isCombMDiag_tstr_nf_movie`).
-/

@[expose] public section

namespace FCT.Truss

namespace Torus

open Zig Zig.Ends LSTower Coord

/-! ### Normality of the movie -/

/-- A planar picture with empty ends is **good**: its marked intervals alternate in parity and
are marked intervals. -/
def GoodPic {j k : ℕ} (Y : Lvl2 j k) : Prop := Y.zig.Parity len1 0 ∧ Y.zig.AllLabels IsMI

lemma goodPic_apex (j k : ℕ) (hj : j % 2 = 0) (hk : k % 2 = 0) :
    GoodPic (Boundary.terminal (intervals j k)).1 :=
  ⟨parity_apex hj hk, allLabels_apex j k⟩

/-- **Padding a saddle slab keeps the planar pictures good.** -/
lemma allLabels_padSlab {s t : Lvl2 2 2} (X : Ends s t) (hX : X.zig.AllLabels GoodPic) :
    (padSlab X).zig.AllLabels GoodPic := fun c =>
  ⟨parity_join parity_cupPiece (parity_join (hX c).1 parity_capPiece),
    allLabels_join (allLabels_apex 0 2) (allLabels_join (hX c).2 (allLabels_apex 2 0))⟩

/-- **Padding a saddle slab adds two to the lengths of its planar pictures.** -/
lemma parity_padSlab {s t : Lvl2 2 2} (X : Ends s t) (hX : X.zig.Parity len2 0) :
    (padSlab X).zig.Parity len2 0 := fun c => by
  have h := hX c
  change (1 + (len2 (X.zig.label.obj c) + 1)) % 2 = _
  change len2 (X.zig.label.obj c) % 2 = _ at h
  omega

/-- The time diagram of a critical cone has good planar pictures. -/
lemma allLabels_cone_goodPic {j k : ℕ} {s t : Lvl2 j k} (hj : j % 2 = 0) (hk : k % 2 = 0)
    (hs : GoodPic s) (ht : GoodPic t) :
    (Boundary.terminal (slabBoundary s t)).1.zig.AllLabels GoodPic :=
  allLabels_cone _ hs (goodPic_apex j k hj hk) ht

/-- **The planar pictures of the movie are good.** -/
lemma allLabels_movieDiagram : movieDiagram.zig.AllLabels GoodPic := by
  have hE : GoodPic emptySlice := ⟨parity_emptySlice, allLabels_emptySlice⟩
  have hC : GoodPic circle := ⟨parity_circle, allLabels_circle⟩
  have hS : GoodPic strands := ⟨parity_strands, allLabels_strands⟩
  have hX : GoodPic exchange := ⟨parity_exchange, allLabels_exchange⟩
  exact allLabels_join (allLabels_join (allLabels_join (allLabels_cone_goodPic rfl rfl hE hC)
    (allLabels_padSlab _ (allLabels_cone_goodPic rfl rfl hS hX)))
    (allLabels_padSlab _ (allLabels_cone_goodPic rfl rfl hX hS)))
    (allLabels_cone_goodPic rfl rfl hC hE)

/-- **The lengths of the planar pictures of the movie alternate in parity**: `0 1 2 3 4 3 2 1 0`
along the time diagram. -/
lemma parity_movieDiagram : movieDiagram.zig.Parity len2 0 := by
  have h1 : len2 (Boundary.terminal (intervals 0 0)).1 % 2 = (1 + 0) % 2 := rfl
  have h1' : len2 (Boundary.terminal (intervals 2 2)).1 % 2 = (1 + 0) % 2 := rfl
  have hE : len2 emptySlice % 2 = 0 % 2 := rfl
  have hC : len2 circle % 2 = 0 % 2 := rfl
  have hS : len2 strands % 2 = 0 % 2 := rfl
  have hX : len2 exchange % 2 = 0 % 2 := rfl
  exact parity_join (parity_join (parity_join (parity_cone _ hE h1 hC)
    (parity_padSlab _ (parity_cone _ hS h1' hX))) (parity_padSlab _ (parity_cone _ hX h1' hS)))
    (parity_cone _ hC h1 hE)

/-- **The torus movie is normal** (Wei's thesis Ex 4.33; Wei `three_layers_normal`): the cut-change
criterion holds at every level of the time diagram. -/
theorem isNormal_movie : movie.IsNormal :=
  isNormal_slab movieDiagram parity_movieDiagram.cuts (fun a => (allLabels_movieDiagram a).1.cuts)
    fun a => cuts_of_allLabels _ (allLabels_movieDiagram a).2

/-! ### Tangle trusses -/

/-- **The torus movie is a `2`-tangle `3`-truss** (MD Defn. 3.1.22): normal, fibrewise open, and
combinatorially `2`-dim transversal at every marked cell. -/
theorem isTangleTruss_movie : movie.IsTangleTruss 2 :=
  isTangle_movie.isTangleTruss isFibOpen_movie isNormal_movie

/-- **The birth is a `2`-tangle `3`-truss.** -/
theorem isTangleTruss_birth : birth.IsTangleTruss 2 :=
  isTangle_birth.isTangleTruss (isFibOpen_doubleCone _) isNormal_birth

/-- **The death is a `2`-tangle `3`-truss.** -/
theorem isTangleTruss_death : death.IsTangleTruss 2 :=
  isTangle_death.isTangleTruss (isFibOpen_doubleCone _) isNormal_death

/-- **The split saddle is a `2`-tangle `3`-truss.** -/
theorem isTangleTruss_splitSaddle : splitSaddle.IsTangleTruss 2 :=
  isTangle_splitSaddle.isTangleTruss (isFibOpen_doubleCone _) isNormal_splitSaddle

/-- **The merge saddle is a `2`-tangle `3`-truss.** -/
theorem isTangleTruss_mergeSaddle : mergeSaddle.IsTangleTruss 2 :=
  isTangle_mergeSaddle.isTangleTruss (isFibOpen_doubleCone _) isNormal_mergeSaddle

/-- **The normal form of the cup fold is a `2`-tangle `3`-truss** (the fold itself is not
normal). -/
theorem isTangleTruss_nf_cupFold : cupFold.nf.tgt.IsTangleTruss 2 :=
  isTangle_cupFold.isTangleTruss_nf (isFibOpen_doubleCone _)

/-- **The normal form of the cap fold is a `2`-tangle `3`-truss.** -/
theorem isTangleTruss_nf_capFold : capFold.nf.tgt.IsTangleTruss 2 :=
  isTangle_capFold.isTangleTruss_nf (isFibOpen_doubleCone _)

/-- **The transversal stratification of the torus movie is a combinatorial manifold diagram**
(MD Thm. 3.1.32 for the movie itself). -/
theorem isCombMDiag_tstr_movie : movie.tstr.IsCombMDiag :=
  isTangleTruss_movie.isCombMDiag_tstr

end Torus

end FCT.Truss
