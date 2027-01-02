/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierVarianceFormula
public import Papers.arxiv_2612_50207.EdgeVarianceFormula
public import Papers.arxiv_2612_50207.MarginalLogPartials
import Mathlib.Tactic

/-! # The two limiting fitted-score variances in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

/-- The variance in the first (`false`) or second (`true`) view, expressed through
the partial derivatives of log q and log r_c in Proposition A.2. -/
noncomputable def explicitScoreVariance (j : Bool) (g k ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := performanceCoordinate g k ρ p
  let L (z : ℝ × ℝ) (a : ℝ) := Real.log (scalarSpectralSq g k z.1 z.2 a)
  let R (z : ℝ × ℝ) (a : ℝ) := Real.log (scalarCriticalSquaredCorrelation g k z.1 z.2 a)
  let Lj := penaltyPartial j (fun z ↦ L z w) p
  if scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2 then
    -(1/2 : ℝ) * (Lj - deriv (L p) w * (penaltyPartial j (fun z ↦ R z w) p / deriv (R p) w))
  else -(1/2 : ℝ) * Lj

/-- The explicit variance agrees everywhere in the positive quadrant with the
previously established limit, the negative partial derivative of the log leading root. -/
theorem explicitScoreVariance_eq_neg_penaltyPartial (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    explicitScoreVariance j g k ρ p =
      -penaltyPartial j (fun z ↦ Real.log (fullRootLimit g k ρ z)) p := by
  by_cases h : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2
  · simpa only [explicitScoreVariance, ite_eq_left h] using
      (outlier_variance_formula j hg hk hx hy h).symm
  · simpa only [explicitScoreVariance, ite_eq_right h,
      performanceCoordinate_eq_stationary (le_of_not_gt h)] using
      (edge_variance_formula j hg hk hx hy (le_of_not_gt h)).symm

/-- Evaluating both fixed-coordinate penalty partials gives 1/(2D) at and below
threshold and adds the signal correction above threshold. Only scalar w derivatives remain. -/
theorem explicitScoreVariance_discriminant (j : Bool) {g k ρ : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    let w := performanceCoordinate g k ρ p
    let γ := if j then k else g
    let l := if j then p.2 else p.1
    let D := Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)
    let L := fun a ↦ Real.log (scalarSpectralSq g k p.1 p.2 a)
    let R := fun a ↦ Real.log (scalarCriticalSquaredCorrelation g k p.1 p.2 a)
    explicitScoreVariance j g k ρ p =
      if scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2 then
        (1 - scalarXi γ l w * (deriv L w / deriv R w)) / (2*D)
      else 1 / (2*D) := by
  intro w γ l D L R
  have hw : 0 < w := (performanceCoordinate_spec (ρ := ρ) hg hk hx hy).1
  obtain ⟨hL,hR⟩ := marginal_log_partials j hg hk hx hy hw
  change penaltyPartial j _ p = -1/D at hL
  change penaltyPartial j _ p = -scalarXi γ l w/D at hR
  unfold explicitScoreVariance
  dsimp only
  by_cases h : scalarCriticalSquaredCorrelation g k p.1 p.2 (stationaryPoint g k p) < ρ^2
  · rw [ite_eq_left h, ite_eq_left h, hL, hR]
    change -(1/2 : ℝ) * (-1/D - deriv L w * (-scalarXi γ l w/D / deriv R w)) = _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [ite_eq_right h, ite_eq_right h, hL]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end Papers.arxiv_2612_50207.SphericalDesign
