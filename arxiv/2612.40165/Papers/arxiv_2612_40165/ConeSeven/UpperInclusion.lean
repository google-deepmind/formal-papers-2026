/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.Seven
public import Papers.arxiv_2612_40165.ConeSeven.SimplicialG
public import Papers.arxiv_2612_40165.ConeSeven.LowerEuler

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Klee's reduction and the inclusion in the orthant

The symmetry of the short vector follows by summing the symmetries of
all the simplicial links. Euler's relation on the seven-polytope is the
extra ingredient that kills the fourth long difference. In dimension six
the corresponding link identity has both sides zero.
-/

open Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n d : ℕ} {P : ConvexPolytope n}

/-- Short symmetry and monotonicity come from the individual vertex
figures, with the dimension of each figure checked before invoking the
simplicial theorem. -/
theorem IsCubical.short_symmetric_unimodal (hc : IsCubical P)
    (hd : P.dim = d) (hd2 : 2 ≤ d) :
    (∀ i < d, shortH d (realFaces P) i = shortH d (realFaces P) (d - 1 - i)) ∧
    (∀ i < (d - 1) / 2, shortH d (realFaces P) i ≤ shortH d (realFaces P) (i + 1)) := by
  let D (v : VertexType P) : DatiFetta P v.val :=
    Classical.choice (esiste_datiFetta P v.property (by change 1 ≤ P.dim; omega))
  have hdD (v : VertexType P) : (D v).politopo.dim = d - 1 := by
    have := (D v).politopo_dim_add_one (by omega)
    omega
  have hv (v : VertexType P) :=
    ((D v).isSimplicial_of_cubical hc (by omega)).symmetric_unimodal (hdD v) (by omega)
  constructor
  · intro i hi
    rw [← hc.hetyei hd hd2 D hi, ← hc.hetyei hd hd2 D (by omega)]
    exact Finset.sum_congr rfl fun v _ => (hv v).1 i (by omega)
  · intro i hi
    rw [← hc.hetyei hd hd2 D (by omega), ← hc.hetyei hd hd2 D (by omega)]
    exact Finset.sum_le_sum fun v _ => (hv v).2 i hi

/-- The middle Dehn–Sommerville equality for dimension seven. -/
theorem IsCubical.middle_seven (hc : IsCubical P) (hd : P.dim = 7) :
    longH 7 (realFaces P) 4 = longH 7 (realFaces P) 3 := by
  have hs := (hc.short_symmetric_unimodal hd (by decide)).1
  exact Cubical.ConeSeven.middle_seven _ (LowerEuler.seven P hd)
    (hs 0 (by decide)).symm (hs 1 (by decide)).symm (hs 2 (by decide)).symm

/-- The third long cubical difference is the sum of the third simplicial
differences of all links, for any family of geometric slices. -/
theorem IsCubical.third_as_sum (hc : IsCubical P) (hd : P.dim = 7)
    (D : ∀ v : VertexType P, DatiFetta P v.val) :
    gSeven P 2 = ∑ v, (simplexH 6 (realFaces (D v).politopo) 3 -
      simplexH 6 (realFaces (D v).politopo) 2) := by
  rw [gSeven, third_eq_short_difference _ (hc.middle_seven hd),
    ← hc.hetyei hd (by decide) D (by decide), ← hc.hetyei hd (by decide) D (by decide),
    ← Finset.sum_sub_distrib]

/-- Third coordinate via Klee's argument. -/
theorem IsCubical.third_nonneg (hc : IsCubical P) (hd : P.dim = 7) :
    0 ≤ gSeven P 2 := by
  let D (v : VertexType P) : DatiFetta P v.val :=
    Classical.choice (esiste_datiFetta P v.property (by change 1 ≤ P.dim; omega))
  rw [hc.third_as_sum hd D]
  refine Finset.sum_nonneg fun v _ => sub_nonneg.mpr ?_
  have hdD : (D v).politopo.dim = 6 := by
    have := (D v).politopo_dim_add_one (by omega)
    omega
  exact (((D v).isSimplicial_of_cubical hc (by omega)).symmetric_unimodal hdD (by decide)).2
    2 (by decide)

/-- In dimension six this argument proves only the equality `0 = 0`. -/
theorem IsCubical.dimension_six (hc : IsCubical P) (hd : P.dim = 6)
    (D : ∀ v : VertexType P, DatiFetta P v.val) :
    longH 6 (realFaces P) 4 = longH 6 (realFaces P) 2 ∧
    longG 6 (realFaces P) 3 + longG 6 (realFaces P) 4 = 0 ∧
    ∑ v, (simplexH 5 (realFaces (D v).politopo) 3 -
      simplexH 5 (realFaces (D v).politopo) 2) = 0 := by
  have h := (hc.short_symmetric_unimodal hd (by decide)).1 2 (by decide)
  obtain ⟨hl, hg⟩ := middle_six (realFaces P) h.symm
  exact ⟨hl, hg, (hc.link_g hd (by decide) D (i := 2) (by decide)).trans hg⟩

/-- First inclusion of Corollary 5.4. Closure preserves all three weak
inequalities. -/
theorem cubicalConeSeven_le_orthant : cubicalConeSeven ≤ orthant := by
  apply (closedHull_le_orthant_iff _).mpr
  rintro _ ⟨m, Q, hc, hd, rfl⟩ i
  fin_cases i
  · exact hc.first_nonneg hd
  · exact hc.second_nonneg hd
  · exact hc.third_nonneg hd

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
