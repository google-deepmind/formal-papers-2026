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

public import Papers.arxiv_2610_02983.Weights.InteriorHeatMatrixEnergy
public import Papers.arxiv_2610_02983.Weights.InteriorHeatBLowerBound
public import Papers.arxiv_2610_02983.Weights.InteriorHeatMixedTerm
public import Papers.arxiv_2610_02983.Spatial.HeatIdentityRegularity

/-! A lower bound for the actual heat bulk expression, with all coefficients internal. -/
public noncomputable section

open Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem interiorGaussianHeat_bulk_lower_bound {S : Set (SpatialCoordinates d)}
    (hS : Bornology.IsBounded S) (c : SpatialCoordinates d) {l : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ → ℝ, ContDiff ℝ ∞ q → ∀ β : ℝ, 0 ≤ β →
      ∀ z : (ℝ × SpatialCoordinates d) → ℝ, ∀ t : ℝ, 1 ≤ q t →
      |deriv q t| ≤ β*(q t)^2 → |deriv (deriv q) t| ≤ β^2*(q t)^3 → ∀ x ∈ S,
      let L := interiorGaussianHeatPhase c l q
      let p := interiorGaussianHeatPsi c l q
      let k := heatConjugationK spaceTimeSpatialDirection (1,0) L p
      4*q t*l*interiorGaussian c l x*directionalEnergy spaceTimeSpatialDirection z (t,x)+
        interiorHeatLeadingCoefficient c l (q t) x*(z (t,x))^2 ≤
      heatCarlemanBulk spaceTimeSpatialDirection (1,0) L k p z (t,x)+
        C*((q t)^2+(β+β^2)*(q t)^3)*(z (t,x))^2 := by
  obtain ⟨C₁,hC₁,hB⟩ := interiorGaussianHeatB_uniform_lower_bound hS c l
  obtain ⟨C₂,hC₂,hmixed⟩ := interiorGaussianHeat_mixed_term_bound hS c hl
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro q hq β hβ z t ht hq₁ hq₂ x hx
  dsimp only
  have hq0 : 0 ≤ q t := by linarith
  have hmatrix := interiorGaussianHeatMatrixEnergy_coercive c l hq z t hq0 x
  have hmix := hmixed q hq z t ht x hx
  have hb := mul_le_mul_of_nonneg_right (hB q hq β hβ t ht hq₁ hq₂ x hx) (sq_nonneg (z (t,x)))
  have henergy : 0 ≤
    q t*l*interiorGaussian c l x*directionalEnergy spaceTimeSpatialDirection z (t,x) :=
    mul_nonneg (by positivity [interiorGaussian_pos c l x]) (directionalEnergy_nonneg _ _ _)
  have hrest : 0 ≤ C₂*(β+β^2)*(q t)^3*(z (t,x))^2 := by positivity
  unfold heatCarlemanBulk
  nlinarith [sq_nonneg (directionalLap spaceTimeSpatialDirection z (t,x)+
    heatConjugationK spaceTimeSpatialDirection (1,0) (interiorGaussianHeatPhase c l q)
      (interiorGaussianHeatPsi c l q) (t,x)*z (t,x))]

end Papers.arxiv_2610_02983
