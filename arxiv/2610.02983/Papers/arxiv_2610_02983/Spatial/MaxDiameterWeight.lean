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

public import Papers.arxiv_2610_02983.Spatial.CellwiseScaledWeight
public import Papers.arxiv_2610_02983.Spatial.SimplicialDiameter

/-! The actual upper mesh-size comparison converts local mesh powers to
powers of the maximum diameter, uniformly in the number of cells. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983.SimplicialPartition
variable {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (SpatialCoordinates d)}
  (M : Papers.arxiv_2610_02983.SimplicialPartition S ι)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cellWeight_mesh_power_le (hS : IsOpen S) (hc : Convex ℝ S)
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) {B : ℝ} (hB : 0 ≤ B)
    (hscale : ∀ i, ℓ i ≤ B * M.cellDiameter i)
    (w : BoundedMultiplier (volume.restrict S)) (u : Lp E 2 (volume.restrict S)) (p : ℕ) :
    (M.cellWeight (fun i => (ℓ i)^p) w).seminorm u ≤ (B*M.maxDiameter)^p*w.seminorm u := by
  apply M.cellWeight_seminorm_le hS hc _ w (by positivity [M.maxDiameter_nonneg])
  intro i
  rw [abs_of_nonneg (pow_nonneg (hℓ i) p)]
  exact pow_le_pow_left₀ (hℓ i) ((hscale i).trans
    (mul_le_mul_of_nonneg_left (M.cellDiameter_le_max i) hB)) p

end Papers.arxiv_2610_02983.SimplicialPartition
