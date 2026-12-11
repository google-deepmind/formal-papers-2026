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

public import Papers.arxiv_2610_02983.Weights.SquaredCellDerivatives
public import Papers.arxiv_2610_02983.Spatial.NodalResidualLp
public import Papers.arxiv_2610_02983.Spatial.AllowedReciprocalWeight

/-! Exact identities between actual squared-weight integrals and the original
allowed multiplier seminorms, including the reciprocal weight. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem allowed_weight_sq_integral (ρ : SpatialProfile (volume.restrict S))
    (w : TimeWeight) (τ t η : ℝ) (u : Lp E 2 (volume.restrict S)) :
    (((ρ.scaled η).multiplier w τ t).seminorm u)^2 =
      ∫ x in S, allowedSquaredWeight ρ.value (w.q t) τ η x*‖u x‖^2 := by
  rw [BoundedMultiplier.seminorm_sq_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [allowedSquaredWeight_multiplier_value]
  simp only [sq_abs]

theorem allowed_inverse_weight_sq_integral (ρ : SpatialProfile (volume.restrict S))
    (w : TimeWeight) (τ t η : ℝ) (u : Lp E 2 (volume.restrict S)) :
    (((ρ.scaled (-η)).multiplier w (-τ) t).seminorm u)^2 =
      ∫ x in S, ‖u x‖^2/allowedSquaredWeight ρ.value (w.q t) τ η x := by
  rw [BoundedMultiplier.seminorm_sq_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [ρ.scaled_multiplier_inverse_value,allowedSquaredWeight_multiplier_value]
  simp only [abs_inv,inv_pow,sq_abs,div_eq_mul_inv,mul_comm]

end Papers.arxiv_2610_02983
