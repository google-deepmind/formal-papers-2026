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

/-! # A source summand for a spectrally bounded coordinate -/

@[expose] public section

namespace Papers.arxiv_2612_42617

/-- A common pointwise calculation for exponential and Gaussian envelopes.
The exponent t gives the reference eigenvalue exp(-t), and the positive rank j
controls the inclusive count N of this coordinate. -/
theorem instance_envelope_kernel_bounds {L U l u t j D N ν c : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hl : 0 < l) (hu : 0 < u)
    (hj : 0 < j) (hc : 0 < c) (hv : 0 ≤ ν + 1)
    (hD : L * Real.exp (-t) ≤ D ∧ D ≤ U * Real.exp (-t))
    (hcount : l * j ≤ N ∧ N ≤ u * j) :
    let w := D^(ν+1)/((D+c)^3*N)
    (c ≤ Real.exp (-t) → (L^(ν+1)/((U+1)^3*u))*(Real.exp ((2-ν)*t)/j) ≤ w) ∧
      w ≤ (U^(ν+1)/(L^3*l))*(Real.exp ((2-ν)*t)/j) ∧
      w ≤ ((U^(ν+1)/l)/c^3)*(Real.exp ((-(ν+1))*t)/j) := by
  intro w
  let b := Real.exp (-t)
  have hb : 0 < b := Real.exp_pos _
  have hd := (mul_pos hL hb).trans_le hD.1
  have hN := (mul_pos hl hj).trans_le hcount.1
  have hnlo : L^(ν+1)*b^(ν+1) ≤ D^(ν+1) := by
    rw [← Real.mul_rpow hL.le hb.le]
    exact Real.rpow_le_rpow (mul_nonneg hL.le hb.le) hD.1 hv
  have hnhi : D^(ν+1) ≤ U^(ν+1)*b^(ν+1) := by
    rw [← Real.mul_rpow hU.le hb.le]
    exact Real.rpow_le_rpow hd.le hD.2 hv
  have hepow : b^(ν+1) = Real.exp ((-t)*(ν+1)) := by
    rw [Real.rpow_def_of_pos hb, show Real.log b = -t from Real.log_exp _]
  have hhead : b^(ν+1)/(b^3*j) = Real.exp ((2-ν)*t)/j := by
    rw [div_mul_eq_div_div,hepow]
    congr 1
    dsimp only [b]
    rw [← Real.exp_natCast_mul, ← Real.exp_sub]
    congr 1
    push_cast
    ring
  have htail : b^(ν+1)/j = Real.exp ((-(ν+1))*t)/j := by
    rw [hepow]
    congr 2
    ring
  change (_ → _ ≤ D^(ν+1)/((D+c)^3*N)) ∧ _ ≤ _ ∧ _ ≤ _
  refine ⟨fun hcb => ?_, ?_, ?_⟩
  · rw [← hhead]
    calc
      _ = (L^(ν+1)*b^(ν+1))/(((U+1)*b)^3*(u*j)) := by
        field_simp [hb.ne',hu.ne',hj.ne',(show U+1 ≠ 0 by positivity)]
      _ ≤ _ := div_le_div₀ (by positivity) hnlo (by positivity)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith only [hD.2, hcb] :
          D+c ≤ (U+1)*b) 3)
          hcount.2 hN.le (by positivity))
  · rw [← hhead]
    calc
      _ ≤ (U^(ν+1)*b^(ν+1))/((L*b)^3*(l*j)) :=
        div_le_div₀ (by positivity) hnhi (by positivity)
          (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : L*b ≤ D+c) 3)
            hcount.1 (by positivity) (by positivity))
      _ = _ := by ring
  · rw [← htail]
    calc
      _ ≤ (U^(ν+1)*b^(ν+1))/(c^3*(l*j)) :=
        div_le_div₀ (by positivity) hnhi (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hc.le (by linarith : c ≤ D+c) 3)
            hcount.1 (by positivity) (by positivity))
      _ = _ := by ring

end Papers.arxiv_2612_42617
