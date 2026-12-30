/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.FiniteRankInstanceMeasurement
public import Papers.arxiv_2612_42617.SpectralUpperRate

/-! # The irreducible loss from noisy features on a gapped spectrum -/

@[expose] public section

open Matrix
open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- The lower spectral gap relates the fixed-signal measurement functional to
the additional oracle loss by a factor of the measurement variance. -/
theorem gap_mul_instancePerturbationRate_le_noise_mul_measurementLoss {p : ℕ}
    (d : Fin p → ℝ) (θ : Feature p) (c : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (hd : ∀ i, d i = 0 ∨ a ≤ d i) :
    a * instancePerturbationRate d θ c ≤ (c : ℝ) * measurementLoss (diagonal d) c θ := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  have hc' : 0 < (c : ℝ) := hc
  have hd₀ (i) : 0 ≤ d i := (hd i).elim (fun h => h.ge) (fun h => ha.le.trans h)
  rw [instancePerturbationRate, measurementLoss_diagonal_eq_sum d hd₀ hc θ,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hd i with hz | hgap
  · simp [hz]
  have hi : 0 < d i := ha.trans_le hgap
  have hden := add_pos hi hc'
  have hcoef : a*d i ≤ (d i+(c:ℝ))^2 :=
    (mul_le_mul_of_nonneg_right hgap hi.le).trans (by
      rw [← sq]
      exact pow_le_pow_left₀ hi.le (le_add_of_nonneg_right c.val_nonneg) 2)
  rw [add_comm (c:ℝ) (d i)]
  calc
    _ = (((c:ℝ)^2*d i*(θ i)^2)/(d i+c)^3)*(a*d i) := by ring
    _ ≤ (((c:ℝ)^2*d i*(θ i)^2)/(d i+c)^3)*(d i+c)^2 :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by field_simp

/-- At the fixed signal, the irreducible measurement loss is of order c.
The constants are uniform over ranks, eigenspace multiplicities and rotations. -/
theorem finiteRank_instanceMeasurementLoss_bounds {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ν ℓ H B a D : ℝ} (c : ℝ≥0) (ha : 0 < a)
    (hd : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) (hne : ∃ i, 0 < d i)
    (hs : TwoSidedInstanceSource d θ ν ℓ H B) (hc : (c : ℝ) ≤ 1)
    (U : Covariance p) (hU : U * Uᵀ = 1) :
    (a*(ℓ*a^(ν+1)/(D+1)^3))*(c:ℝ) ≤ measurementLoss (U*diagonal d*Uᵀ) c (rotateFeature U θ) ∧
      measurementLoss (U*diagonal d*Uᵀ) c (rotateFeature U θ) ≤ B^2*(c:ℝ) := by
  rw [measurementLoss_orthogonal U hU]
  rcases eq_zero_or_pos c with rfl | hcpos
  · simp
  have hc' : 0 < (c : ℝ) := hcpos
  have hd₀ (i) : 0 ≤ d i := (hd i).elim (fun h => h.ge) (fun h => ha.le.trans h.1)
  constructor
  · apply le_of_mul_le_mul_left (a := (c:ℝ)) _ hc'
    calc
      _ = a*((ℓ*a^(ν+1)/(D+1)^3)*(c:ℝ)^2) := by ring
      _ ≤ a * instancePerturbationRate d θ c := mul_le_mul_of_nonneg_left
        (finiteRank_instancePerturbation_bounds c ha hd hne hs hc).1 ha.le
      _ ≤ _ := gap_mul_instancePerturbationRate_le_noise_mul_measurementLoss d θ c ha
        (fun i => (hd i).imp_right And.left)
  · rw [measurementLoss_diagonal_eq_sum d hd₀ hcpos θ]
    calc
      _ ≤ ∑ i, (c:ℝ)*(θ i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hc' (hd₀ i))).2
        nlinarith only [sq_nonneg (c:ℝ)]
      _ = (c:ℝ)*‖θ‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      _ ≤ (c:ℝ)*B^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (norm_nonneg _) hs.norm_lt.le 2) c.val_nonneg
      _ = _ := mul_comm _ _

end Papers.arxiv_2612_42617
