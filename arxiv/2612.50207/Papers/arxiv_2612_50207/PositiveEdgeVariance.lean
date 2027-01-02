/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExplicitScoreVariance

/-! # Positivity of the limiting score variances at the noise edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

/-- At and below the detection threshold the limiting score variance in either view
is the reciprocal of twice the positive square root of the marginal discriminant. -/
theorem explicitScoreVariance_pos_of_le_critical (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p)) :
    0 < explicitScoreVariance j g k ρ p := by
  have hw := (performanceCoordinate_spec (ρ := ρ) hg hk hx hy).1
  rw [explicitScoreVariance_discriminant j hg hk hx hy, ite_eq_right (not_lt.mpr hsub)]
  apply div_pos one_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr ?_))
  cases j
  · exact (scalar_root_spec hg hx hw.le).1
  · exact (scalar_root_spec hk hy hw.le).1

end Papers.arxiv_2612_50207.SphericalDesign
