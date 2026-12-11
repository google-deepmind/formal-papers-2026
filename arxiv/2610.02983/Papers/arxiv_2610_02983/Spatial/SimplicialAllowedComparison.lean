module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.SimplicialDiameter
public import Papers.arxiv_2610_02983.Weights.SpatialComparison

/-! Uniform comparison with the actual allowed weight at any point of a cell. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)

theorem maxDiameter_mul_q_le (w : TimeWeight) {δ : ℝ} (hm : M.maxDiameter * w.max ≤ δ) (t : ℝ) :
    M.maxDiameter*w.q t ≤ δ :=
  (mul_le_mul_of_nonneg_left (w.upper t) M.maxDiameter_nonneg).trans hm

theorem allowedWeight_cell_comparison (ρ : SpatialProfile (volume.restrict S)) {L : ℝ}
    (hL : 0 ≤ L)
    (hρ : ∀ x ∈ closure S, ∀ y ∈ closure S, |ρ.value x - ρ.value y| ≤ L * dist x y)
    (w : TimeWeight) (τ t η : ℝ) (hη : |η| = 1) (hm : M.maxDiameter * w.q t ≤ 1)
    (i : ι) {x y : SpatialCoordinates d} (hx : x ∈ M.cell i) (hy : y ∈ M.cell i) :
    |((ρ.scaled η).multiplier w τ t).value x| ≤
        Real.exp L*((ρ.scaled η).multiplier w τ t).value y ∧
      ((ρ.scaled η).multiplier w τ t).value y ≤
        Real.exp L*|((ρ.scaled η).multiplier w τ t).value x| := by
  have hb : |ρ.value x-ρ.value y| ≤ L*M.cellDiameter i :=
    (hρ x (M.inside i hx) y (M.inside i hy)).trans
      (mul_le_mul_of_nonneg_left (M.dist_le_cellDiameter i hx hy) hL)
  have he : Real.exp ((L*M.cellDiameter i)*w.q t) ≤ Real.exp L := by
    apply Real.exp_le_exp.mpr
    have hm' := (mul_le_mul_of_nonneg_right (M.cellDiameter_le_max i) (w.nonneg t)).trans hm
    nlinarith [mul_le_mul_of_nonneg_left hm' hL]
  rw [abs_of_pos (ρ.scaled_multiplier_pos η w τ t x)]
  constructor
  · exact (ρ.scaled_multiplier_spatial_le η hη w τ t hb).trans
      (mul_le_mul_of_nonneg_right he (ρ.scaled_multiplier_pos η w τ t y).le)
  · have hb' : |ρ.value y-ρ.value x| ≤ L*M.cellDiameter i := by
      simpa only [abs_sub_comm] using hb
    exact (ρ.scaled_multiplier_spatial_le η hη w τ t hb').trans
      (mul_le_mul_of_nonneg_right he (ρ.scaled_multiplier_pos η w τ t x).le)

end Papers.arxiv_2610_02983.SimplicialPartition
