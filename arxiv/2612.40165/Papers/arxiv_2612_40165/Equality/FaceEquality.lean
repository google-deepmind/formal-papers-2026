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

public import Papers.arxiv_2612_40165.Equality.EdgeEquality
public import Papers.arxiv_2612_40165.FaceBounds.AllRanks

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Theorem 5.1, equality in an individual face bound

For each admissible index, the incidence estimate detects the edge
surplus with a positive coefficient. The facet has a different formula,
so its coefficient is treated separately. The converses follow by the
exact increments of a facet stacking.
-/

open Set
attribute [local instance low] Classical.propDecidable

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ} {P : ConvexPolytope n}

theorem IsCubical.face_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ P.dim - 2) :
    (P.dim.choose i + (P.dim - 1).choose (i - 1)) * P.vertices.card =
      2 ^ i * faceNumber P i + 2 ^ P.dim * (P.dim - 1).choose (i - 1) ↔
      IsStackedCubical P := by
  refine ⟨fun he => (hc.edge_equality_iff_stacked hd).mp ?_,
    fun hs => hs.face_equality (by omega) i hi hid⟩
  exact Cubical.MPW.edge_eq_of_face_eq (A := 0) hi (by omega)
    (hc.edge_bound_high_dimension_nat _ hd) (hc.face_mpw_incidence _ hd i hi hid)
    (by simpa only [Nat.mul_zero, Nat.add_zero] using he)

theorem IsCubical.facet_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    (P.dim - 1) * P.vertices.card =
      2 ^ (P.dim - 2) * faceNumber P (P.dim - 1) + (P.dim - 2) * 2 ^ (P.dim - 1) ↔
      IsStackedCubical P := by
  refine ⟨fun he => (hc.edge_equality_iff_stacked hd).mp ?_,
    fun hs => hs.facet_equality (by omega)⟩
  apply Cubical.MPW.edge_eq_of_facet_eq (A := 0) (by omega)
    (hc.edge_bound_high_dimension_nat _ hd) (hc.facet_mpw_incidence _ hd)
  have hp : (2 : ℕ) ^ P.dim = 2 * 2 ^ (P.dim - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hq : (2 : ℕ) ^ (P.dim - 1) = 2 * 2 ^ (P.dim - 2) := by
    rw [mul_comm, ← pow_succ, show P.dim - 2 + 1 = P.dim - 1 by omega]
  rw [mul_assoc, he, hp, hq]
  ring

/-- The non-facet equality in the manuscript's real normalization. -/
theorem IsCubical.face_real_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim)
    (i : ℕ) (hi : 1 ≤ i) (hid : i ≤ P.dim - 2) :
    ((P.dim.choose i : ℝ) + (P.dim - 1).choose (i - 1)) / 2 ^ i * P.vertices.card -
      2 ^ (P.dim - i) * (P.dim - 1).choose (i - 1) = faceNumber P i ↔
      IsStackedCubical P := by
  have hp : (2 : ℝ) ^ i * 2 ^ (P.dim - i) = 2 ^ P.dim := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ P.dim)]
  have hn : (2 : ℝ) ^ i ≠ 0 := by positivity
  rw [← hc.face_equality_iff_stacked hd i hi hid, ← mul_right_inj' hn, mul_sub,
    ← mul_assoc, mul_div_cancel₀ _ hn, ← mul_assoc, hp, sub_eq_iff_eq_add]
  norm_cast

/-- The facet equality in the manuscript's real normalization. -/
theorem IsCubical.facet_real_equality_iff_stacked (hc : IsCubical P) (hd : 4 ≤ P.dim) :
    ((P.dim : ℝ) - 1) / 2 ^ (P.dim - 2) * P.vertices.card -
      2 * ((P.dim : ℝ) - 2) = faceNumber P (P.dim - 1) ↔ IsStackedCubical P := by
  have hp : (2 : ℝ) ^ (P.dim - 2) * 2 = 2 ^ (P.dim - 1) := by
    rw [← pow_succ, show P.dim - 2 + 1 = P.dim - 1 by omega]
  have hn : (2 : ℝ) ^ (P.dim - 2) ≠ 0 := by positivity
  have hd1 : 1 ≤ P.dim := by omega
  have hd2 : 2 ≤ P.dim := by omega
  rw [← hc.facet_equality_iff_stacked hd, ← mul_right_inj' hn, mul_sub,
    ← mul_assoc, mul_div_cancel₀ _ hn, ← mul_assoc, hp, sub_eq_iff_eq_add,
    mul_comm ((2 : ℝ) ^ (P.dim - 1))]
  norm_cast

end PolytopeGeometry

end Papers.arxiv_2612_40165
