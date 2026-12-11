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

public import Papers.arxiv_2610_02983.Spatial.WeightedSobolevNorm

/-! The actual order-one weighted Sobolev norm and nonnegative square bounds. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983

theorem WeakSobolevJet.heat_weightedNorm_sq
    {d : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
    {S : Set (SpatialCoordinates d)} (q : ℝ) (σ : BoundedMultiplier ν)
    (u : WeakSobolevJet d 1 ν S) :
    (weightedNorm q σ u)^2 = q^2*(σ.seminorm (value u))^2+(σ.seminorm (field 1 u))^2 := by
  rw [weightedNorm_sq,weightedSq,Fin.sum_univ_two]
  norm_num only [Fin.val_zero,Fin.val_one,Nat.sub_zero,Nat.sub_self,pow_one,pow_zero,one_mul]
  rw [weighted_zero_eq]
  ring

theorem nonneg_le_sqrt_mul_of_sq_le {x C b : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (h : x ^ 2 ≤ C * b ^ 2) : x ≤ Real.sqrt C*b := by
  apply (sq_le_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
  simpa only [mul_pow,Real.sq_sqrt hC] using h

end Papers.arxiv_2610_02983
