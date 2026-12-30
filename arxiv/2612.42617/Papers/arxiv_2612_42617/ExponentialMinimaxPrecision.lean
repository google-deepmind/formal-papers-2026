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

public import Papers.arxiv_2612_42617.ExponentialMinimax
public import Papers.arxiv_2612_42617.PolynomialMinimaxPrecision

/-! # Measurement precision for the exponential minimax learning risk -/

@[expose] public section

open Filter Asymptotics
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2612_42617

/-- The noisy-feature minimax learning risk retains the noiseless order if and
only if the measurement variance is O((log n / n)^(1/min(ν,2))). -/
theorem exponential_minimax_risk_precision (σsq : ℝ≥0) {η L U R ν φlo φhi : ℝ}
    (hη : 0 < η) (hL : 0 < L) (hLU : L ≤ U) (hR : 0 < R) (hν : 1 ≤ ν)
    (hσ : 0 < σsq) (hφlo : 0 < φlo) (hφhi : 0 ≤ φhi)
    {p : ℕ → ℕ} (S : (n : ℕ) → Set (Fin (p n) → ℝ)) (c : ℕ → ℝ≥0)
    (h : ExponentialModel S c η L U φlo φhi) :
    let x := fun n : ℕ => Real.log n/n
    ((fun n => (minimaxLearningRisk n (S n) ν R (c n) σsq).toReal) =O[atTop] x) ↔
      (fun n => (c n:ℝ)) =O[atTop] (fun n => (x n)^(min ν 2)⁻¹) := by
  intro x
  let q := min ν 2
  have hq : 0 < q := lt_min (zero_lt_one.trans_le hν) zero_lt_two
  have hx (n : ℕ) : 0 ≤ x n := div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg _)
  obtain ⟨m,M,hm,hM,hrate⟩ := exponential_minimax_rate σsq hη hL hLU hR hν hσ hφlo hφhi
  have htheta := isTheta_toReal_of_eventually_ofReal_bounds
    (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) (fun n => x n+(c n:ℝ)^q) hm hM
    (fun n => add_nonneg (hx n) (Real.rpow_nonneg (c n).val_nonneg _)) (hrate S c h)
  exact htheta.isBigO_congr_left.trans (learning_precision_of_add_rpow x hx c hq)

end Papers.arxiv_2612_42617
