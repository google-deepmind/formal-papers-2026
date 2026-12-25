module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.BallBond
public import Papers.sandpile_density.BoxDensity

/-!
# Comparing the two formulas for the mean degree

A bond at the origin has one of the two signs along a coordinate axis.
Counting by signs gives the same degree as summing over the incident
bonds. Consequently the two definitions of the conditional half-degree
agree with the same factor of two.
-/

namespace Papers.sandpile_density

@[expose] public section

open SandpileBall MeasureTheory

namespace SandpileIntegration

variable {d : ℕ}

/-- Counting the incident bonds by signed coordinate direction keeps each
bond exactly once. -/
theorem ball_deg_zero (ω : Config d) :
    (degree ω 0 : ℝ) = Sandpile.ClusterExpansion.degZeroR ω := by
  rw [degree, Nat.cast_sum, Sandpile.ClusterExpansion.degZeroR,
    Sandpile.ClusterExpansion.incidentBonds,
    Finset.sum_image (Sandpile.ClusterExpansion.stepBond_injective _).injOn,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [bondIndicator, Sandpile.ClusterExpansion.stepBond, ball_unitVec]

/-- Both expressions are the conditional half-degree when the percolation
probability is positive. At probability zero both ratios evaluate to zero
by the convention for division in Lean. -/
theorem ball_half_degree (d : ℕ) (p : unitInterval) :
    clusterHalfDegree d p = Sandpile.ClusterExpansion.meanHalfDeg d p := by
  rw [clusterHalfDegree, integral_indicator (measurableSet_mem_infiniteCluster 0),
    ball_inf_event, ball_percolation, ball_theta,
    Sandpile.ClusterExpansion.meanHalfDeg, Sandpile.ClusterExpansion.thetaMulMOf]
  simp_rw [ball_deg_zero]
  rw [div_mul_eq_div_div, one_div, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv]

end SandpileIntegration

end

end Papers.sandpile_density
