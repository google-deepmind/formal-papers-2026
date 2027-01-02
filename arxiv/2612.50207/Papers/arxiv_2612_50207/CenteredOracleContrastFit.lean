/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OracleRidgeScaling
public import Papers.arxiv_2612_50207.SphericalOracleUnitAction

/-! # Posterior utility of the centered and contrast oracle fits -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory

/-- At a simple leading root the two oracle fits have exactly equal posterior
utility, for every posterior distribution on the signal directions. -/
theorem IsCenteringContrast.spherical_oracle_utility_centered_of_gap
    {m p q : ℕ} {O : Matrix (Fin (m+1)) (Fin m) ℝ} {ρ : ℝ}
    (hO : IsCenteringContrast O) (d : SphericalSample (m+1) p q)
    (μ : Measure (SphericalParameters p q)) (hm : 0 < m) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hgap : 0 < sphericalOracleFitGap m p q ρ (contrastRows O d)) :
    let x := sphericalOracleUnitAction (m+1) p q ρ (sphericalAnalysisSample true d)
    let y := sphericalOracleUnitAction m p q ρ (contrastRows O d)
    let U := fun θ : SphericalParameters p q ↦ θ.1.val
    let V := fun θ : SphericalParameters p q ↦ θ.2.val
    posteriorUtility μ U V x.1.val x.2.val = posteriorUtility μ U V y.1.val y.2.val := by
  obtain ⟨s, hs, he⟩ := hO.spherical_oracle_direction_centered_of_gap d hm hρ hρ₁ hgap
  have hc : 0 < ((m : ℝ)/(m+1 : ℕ)) := div_pos (Nat.cast_pos.mpr hm) (by positivity)
  have hs₀ : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  exact sphericalOracleUnitAction_utility_eq_of_smul _ _ μ
    (mul_ne_zero hs₀ (inv_ne_zero (Real.sqrt_pos.mpr hc).ne')) he

end Papers.arxiv_2612_50207
