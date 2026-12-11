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

public import Papers.arxiv_2610_02983.Weights.InteriorHeatPotential
public import Papers.arxiv_2610_02983.Weights.HeatAbsorptionParameters

/-! Pointwise absorption for the actual heat-cross potential and observation indicator. -/
public noncomputable section

open Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem interiorHeat_observation_absorption (c : SpatialCoordinates d) (l : ℝ)
    (W : Set (SpatialCoordinates d)) (x : SpatialCoordinates d)
    {a m K C Q β E Z : ℝ} (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : a ≤ l * interiorGaussian c l x)
    (hm : m ≤ interiorHeatPotential c l x + W.indicator (fun _ => K) x)
    (hsmall : C * (Q ^ 2 + (β + β ^ 2) * Q ^ 3) ≤ (m / 2) * Q ^ 3) :
    a*Q*E+(m/2)*Q^3*Z^2+C*(Q^2+(β+β^2)*Q^3)*Z^2 ≤
      Q*l*interiorGaussian c l x*E+Q^3*interiorHeatPotential c l x*Z^2+
        K*W.indicator (fun _ => Q^3*Z^2) x := by
  classical
  have h1 := mul_le_mul_of_nonneg_right ha (mul_nonneg hQ hE)
  have h2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ Q^3*Z^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg Z)
  by_cases hx : x ∈ W
  · simp only [indicator_of_mem hx] at h2 ⊢
    nlinarith
  · simp only [indicator_of_notMem hx] at h2 ⊢
    nlinarith

end Papers.arxiv_2610_02983
