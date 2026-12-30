/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeHalfLengthIntegral

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

variable {G : ℝ → ℝ≥0∞} {H : ℂ → ℝ≥0∞}

/-- `difference` is given by `ENNReal.ofReal (‖f w - u‖^2 / ‖w‖^2)`. -/
def difference (u : ℂ) (f : ℂ → ℂ) (w : ℂ) :=
  ENNReal.ofReal (‖f w - u‖^2 / ‖w‖^2)

/-- `penalty` is given by `klTerm (‖u‖^2) (‖f w‖^2)`. -/
def penalty (u : ℂ) (f : ℂ → ℂ) (w : ℂ) := klTerm (‖u‖^2) (‖f w‖^2)

theorem local_estimate (hf : AnalyticOnNhd ℂ f halfDisk) (h0 : f 0 = 1) :
    targetIntegral (fun t => entropy (f t)) ≤
      ENNReal.ofReal (128/3) * boundaryIntegral (difference 1 f) := by
  have hh := (interval_lower _).trans ((boundary_mean hf h0).trans (boundary_bound _))
  have hd : gradient (fun w => ENNReal.ofReal (residual (f w))) = difference 1 f := by
    funext w
    rw [gradient,difference,residual,← ENNReal.ofReal_mul (by positivity),one_div,
      inv_mul_eq_div]
  rw [hd] at hh
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : 0 < (3:ℝ)/16)) ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc (ENNReal.ofReal _),← ENNReal.ofReal_mul (by norm_num),
    show (3:ℝ)/16 * (128/3) = 8 by norm_num]
  exact hh

theorem boundary_scale (H : ℂ → ℝ≥0∞) (a : ℝ) :
    boundaryIntegral (fun w => ENNReal.ofReal a * H w) =
      ENNReal.ofReal a * boundaryIntegral H := by
  rw [boundaryIntegral,boundaryIntegral,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,mul_add,mul_left_comm (ENNReal.ofReal 8)]

theorem target_scale (H : ℂ → ℝ≥0∞) (a : ℝ) :
    targetIntegral (fun w => ENNReal.ofReal a * H w) =
      ENNReal.ofReal a * targetIntegral H := by
  rw [targetIntegral,targetIntegral,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem difference_scale (u : ℂ) (hu : u ≠ 0) (f : ℂ → ℂ) (w : ℂ) :
    ENNReal.ofReal (‖u‖^2) * difference 1 (fun v => f v / u) w = difference u f w := by
  rw [difference,difference,← ENNReal.ofReal_mul (sq_nonneg _),div_sub_one hu,
    norm_div,div_pow,← mul_div_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]

theorem penalty_bound (hf : AnalyticOnNhd ℂ f halfDisk) (h0 : f 0 ≠ 0) :
    targetIntegral (penalty (f 0) f) ≤
      ENNReal.ofReal (128/3) * boundaryIntegral (difference (f 0) f) := by
  let g := fun w => f w / f 0
  have hg : AnalyticOnNhd ℂ g halfDisk := fun z hz =>
    (hf z hz).div analyticAt_const h0
  have hh := local_estimate hg (div_self h0)
  have he : penalty (f 0) f = fun t => ENNReal.ofReal (‖f 0‖^2) * entropy (g t) :=
    funext fun w => entropy_kl _ _ h0
  rw [he,target_scale]
  refine (mul_le_mul' le_rfl hh).trans_eq ?_
  rw [mul_left_comm,← boundary_scale]
  simp only [g,difference_scale _ h0]

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
