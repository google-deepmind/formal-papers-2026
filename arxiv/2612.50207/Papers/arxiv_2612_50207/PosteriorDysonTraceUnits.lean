/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PosteriorSchurTrace
public import Papers.arxiv_2612_50207.SphericalDysonSchur
import Mathlib.Tactic

/-! # Changing units in the sample-space trace matrix at the oracle penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

/-- At the shift `ρ`, rescaling the two marginal traces from posterior units to
ridge units and rescaling the resulting effective trace matrix back gives the
sample-space matrix at zero in the posterior Dyson equations. -/
theorem oracle_scaled_dysonTraceMatrix (ρ θx θy : ℝ) (hρ : ρ ≠ 0) (hr : 1 - ρ^2 ≠ 0)
    (hΔ : 1 - ρ^2 * θx * θy ≠ 0) :
    let a := ρ / (1 - ρ^2)
    a • dysonTraceMatrix ρ (a * (1 - θx)) (a * (1 - θy)) = oraclePosteriorTraceMatrix ρ θx θy := by
  intro a
  have hD : dysonDenom ρ (a*(1-θx)) (a*(1-θy)) = (1-ρ^2*θx*θy)/(1-ρ^2) := by
    dsimp [a, dysonDenom]
    field_simp [hr]
    ring
  have hnum (s : ℝ) : ρ + (ρ^2-1)*(a*(1-s)) = ρ*s := by
    dsimp [a]
    field_simp [hr]
    ring
  rw [dysonTraceMatrix_entries (hD ▸ div_ne_zero hΔ hr), hD, hnum, hnum,
    oraclePosteriorTraceMatrix_entries ρ θx θy hρ hΔ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a] <;> field_simp [hr,hΔ]

end Papers.arxiv_2612_50207.SphericalDesign
