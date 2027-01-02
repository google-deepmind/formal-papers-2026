/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ContinuousFullRootLimit
public import Papers.arxiv_2612_50207.EffectiveTraceContinuation
public import Papers.arxiv_2612_50207.EndpointExteriorTargets
public import Papers.arxiv_2612_50207.ExteriorScalarInverse
import Mathlib.Tactic

/-! # Strict upper bound on the limiting leading ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Set

/-- At spectral level one the signal Schur determinant stays positive even for
unit population correlation, since both ridge penalties are positive. -/
theorem scalarCriticalSquaredCorrelation_exterior_one_gt_one {g k : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    1 < scalarCriticalSquaredCorrelation g k z.1 z.2 (exteriorScalarInverse g k z 1) := by
  let z₁ := exteriorTracePair g k z.1 z.2 1
  have he : (candidateEdgeValues g k z).1 < 1 := scalarSpectral_stationary_lt_one hg hk hx hy
  obtain ⟨hw,_⟩ := exteriorScalarInverse_spec hg hk hx hy he
  obtain ⟨hu,hv,hD,hcoord,hreg⟩ := exteriorTracePair_dyson_spec hg hk hx hy he
  obtain ⟨hb,hF⟩ := exteriorDysonTrace_one hg hk hx hy
  let a := (1 + z₁.1 + z₁.2)⁻¹
  have ha : 0 < a := inv_pos.mpr hb
  have hd : 0 < (schurFromTraces z.1 z.2 1 1 (dysonTraceMatrix 1 z₁.1 z₁.2)).det := by
    rw [hF, det_fin_two]
    have heq : (z.1 + a) * (z.2 + a) - (-a)*(-a) = z.1*z.2 + z.1*a + z.2*a := by ring
    simpa [schurFromTraces, signalPenalty, dysonCoefficient, a, z₁, Matrix.smul_apply,
      diagonal_apply, mul_add, add_mul] using
      (show 0 < (z.1 + a) * (z.2 + a) - (-a)*(-a) by rw [heq]; positivity)
  have hcrit := (hD.schur_det_sign 1 hg hk hu hv hreg).2.2.mp hd
  rw [hcoord] at hcrit
  have hscalar := hD.critical_eq_scalar hcoord hg hk hx hy zero_lt_one hu hv hw.1
  simpa only [one_pow, hscalar, scalarCriticalSquaredCorrelation] using hcrit

/-- The full limiting root lies strictly below one for either sign of the population
correlation, including the endpoints of the admissible correlation interval. -/
theorem fullRootLimit_lt_one {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| ≤ 1) :
    fullRootLimit g k ρ z < 1 := by
  unfold fullRootLimit
  by_cases hs : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)
  · rw [performanceCoordinate_eq_stationary hs]
    exact scalarSpectral_stationary_lt_one hg hk hx hy
  have he : (candidateEdgeValues g k z).1 < 1 := scalarSpectral_stationary_lt_one hg hk hx hy
  obtain ⟨hw, hlevel⟩ := exteriorScalarInverse_spec hg hk hx hy he
  obtain ⟨hfit,hcrit⟩ := performanceCoordinate_outlier_spec hg hk hx hy (lt_of_not_ge hs)
  have hρ' : ρ^2 ≤ 1 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
  have hbefore : exteriorScalarInverse g k z 1 < performanceCoordinate g k ρ z := by
    by_contra! hle
    have hmono := (scalarCriticalSquaredCorrelation_strictAntiOn hg hk hx hy).antitoneOn
      hfit.1 hw.1 hle
    exact (not_lt_of_ge (hmono.trans (hcrit.trans_le hρ')))
      (scalarCriticalSquaredCorrelation_exterior_one_gt_one hg hk hx hy)
  exact (exterior_strictAntiOn hg hk hx hy hw hfit hbefore).trans_eq hlevel

end Papers.arxiv_2612_50207.SphericalDesign
