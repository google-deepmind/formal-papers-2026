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

public import Papers.arxiv_2612_42617.InstanceSource
public import Papers.arxiv_2612_42617.SourceOracleGap

/-! # An irreducible measurement gap from one fixed-signal coordinate -/

@[expose] public section

open Matrix MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2612_42617

/-- A positive coordinate with bounded inclusive rank gives a uniform loss
lower bound for the same signal. Its squared norm gives the upper bound. -/
theorem instance_measurementLoss_of_pivot {p : ℕ} {d : Fin p → ℝ} {θ : Feature p}
    {ν ℓ H B D U J : ℝ} (c : ℝ≥0) (hd₀ : ∀ i, 0 ≤ d i) (j : Fin p)
    (hs : TwoSidedInstanceSource d θ ν ℓ H B) (hD : 0 < D)
    (hj : D ≤ d j) (hU : d j ≤ U) (hcount : (eigenvalueCountAt d (d j) : ℝ) ≤ J)
    (hc : (c : ℝ) ≤ 1) (V : Covariance p) (hV : V * Vᵀ = 1) :
    (ℓ*D^ν/J/(U+1))*(c:ℝ) ≤ measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ∧
      measurementLoss (V*diagonal d*Vᵀ) c (rotateFeature V θ) ≤ B^2*(c:ℝ) := by
  rw [measurementLoss_orthogonal V hV]
  rcases eq_zero_or_pos c with rfl | hcpos
  · simp
  have hc' : 0 < (c:ℝ) := hcpos
  rw [measurementLoss_diagonal_eq_sum d hd₀ hcpos]
  constructor
  · have hjp := hD.trans_le hj
    have hF : 0 < eigenvalueCountAt d (d j) := Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    have hJ : 0 < J := (Nat.cast_pos.mpr hF).trans_le hcount
    have hℓ := hs.positiveLower
    have hen : ℓ*D^ν/J ≤ d j*(θ j)^2 := le_trans
      (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD.le hj
          (zero_le_one.trans hs.smoothness.le)) hℓ.le)
        (Nat.cast_pos.mpr hF) hcount) (hs.energy j hjp).1
    change (ℓ*D^ν/J/(U+1))*(c:ℝ) ≤ _
    calc
      _ ≤ ((d j*(θ j)^2)/((c:ℝ)+d j))*(c:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ c.val_nonneg
        exact div_le_div₀ (by positivity) hen (add_pos hc' hjp) (by linarith)
      _ = ((c:ℝ)*d j/(c+d j))*(θ j)^2 := by ring
      _ ≤ _ := Finset.single_le_sum (f := fun i => ((c:ℝ)*d i/(c+d i))*(θ i)^2)
        (fun (i : Fin p) _ => by positivity [hd₀ i]) (Finset.mem_univ j)
  · calc
      _ ≤ ∑ i, (c:ℝ)*(θ i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hc' (hd₀ i))).mpr
        nlinarith only [sq_nonneg (c:ℝ)]
      _ = (c:ℝ)*‖θ‖^2 := by rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      _ ≤ (c:ℝ)*B^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (norm_nonneg _) hs.norm_lt.le 2) c.val_nonneg
      _ = _ := mul_comm ..

end Papers.arxiv_2612_42617
