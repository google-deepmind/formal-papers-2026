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

public import Papers.arxiv_2612_42617.InstanceBiasAttenuation
public import Papers.arxiv_2612_42617.ExpectedVarianceRate

/-! # The localized fluctuation term for a fixed signal -/

@[expose] public section

open scoped NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

/-- At the fixed-instance tuning, the localized term in the Gaussian bias
inequality is paid for by the structured and signal-dependent rates. The
constant is uniform under a bound on the tuning and the signal norm. -/
theorem instanceBiasFluctuation_at_tuning (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i)
    (θ : Feature p) {B : ℝ} (hθ : ‖θ‖ ≤ B) (c σsq : ℝ≥0) (hσ : 0 < σsq)
    {t ν A Λ : ℝ} (ht : 0 < t) (htdef : t = cleanCrossoverScale n {d} 1 ν σsq)
    (hA : 0 < A) (hcap : A * max t (c : ℝ) ≤ Λ)
    (hη : (classEigenvalueCount {d} (2 * t) : ℝ) / n ≤ 1) :
    let r := A*max t (c:ℝ)
    let η := (classEigenvalueCount {d} (2*t) : ℝ)/n
    (η+((c:ℝ)/r)^2) * sourceLocalizedNorm d c r (sourceObserved d c 1 θ) ≤
      ((2/(σsq:ℝ))*(Λ*B^2)+A^2+1) *
        (classStructuredRate n {d} c σsq ν 1 + instancePerturbationRate d θ c) := by
  intro r η
  let S := classStructuredRate n {d} c σsq ν 1
  let W := instancePerturbationRate d θ c
  let N := sourceLocalizedNorm d c r (sourceObserved d c 1 θ)
  let C := (2/(σsq:ℝ))*(Λ*B^2)
  have hr : 0 < r := mul_pos hA (ht.trans_le (le_max_left ..))
  have hΛ : 0 ≤ Λ := hr.le.trans hcap
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : 0 ≤ S := classStructuredRate_nonneg (Set.singleton_nonempty _) c σsq ν 1
  have hW : 0 ≤ W := by
    dsimp [W,instancePerturbationRate]
    exact Finset.sum_nonneg fun i _ => by positivity [hd i]
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hloc := instanceLocalizedNorm_bounds d hd θ c hr
  have hbudget : η*N ≤ C*S + A^2*W := by
    by_cases hct : (c:ℝ) ≤ t
    · have hcount : η ≤ (2/(σsq:ℝ))*S := by
        have hstep := eigenvalueCount_div_le_structuredRateAt (Set.mem_singleton d) c σsq hσ
          ht htdef (show t < 2*t by linarith) (hct.trans (by linarith : t ≤ 2*t))
        simpa only [η, classEigenvalueCount, Set.image_singleton, csSup_singleton] using hstep.trans
          (mul_le_mul_of_nonneg_left
            (structuredRateAt_le_classStructuredRate (Set.mem_singleton d) c σsq ν 1 (show 0 <
              2*t by positivity))
            (by positivity))
      have hN : N ≤ Λ*B^2 := hloc.1.trans
        (mul_le_mul hcap (pow_le_pow_left₀ (norm_nonneg _) hθ 2) (sq_nonneg _) hΛ)
      calc η*N ≤ η*(Λ*B^2) := mul_le_mul_of_nonneg_left hN hη₀
           _ ≤ ((2/(σsq:ℝ))*S)*(Λ*B^2) := mul_le_mul_of_nonneg_right hcount (by positivity)
           _ = C*S := by dsimp [C]; ring
           _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hW)
    · have htc := lt_of_not_ge hct
      have hc : 0 < c := ht.trans htc
      have hN : N ≤ A^2*W := by
        simpa only [N,r,max_eq_right htc.le] using
          (instanceBias_at_measurement (by norm_num : 0 < 1) d hd θ hc hA).2
      calc η*N ≤ η*(A^2*W) := mul_le_mul_of_nonneg_left hN hη₀
           _ ≤ 1*(A^2*W) := mul_le_mul_of_nonneg_right hη (mul_nonneg (sq_nonneg _) hW)
           _ ≤ _ := by linarith only [mul_nonneg hC hS]
  change (η+((c:ℝ)/r)^2)*N ≤ (C+A^2+1)*(S+W)
  rw [add_mul]
  have hnoise : ((c:ℝ)/r)^2*N ≤ W := hloc.2
  nlinarith only [hbudget, hnoise, hS, mul_nonneg hC hW, mul_nonneg (sq_nonneg A) hS]

end Papers.arxiv_2612_42617
