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

public import Papers.quantum_learning_and_measurement.LearnBridgeDirectSignal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Quadratic upper and lower bounds for direct observation of the normal field
-/

open MeasureTheory Filter Finset ProbabilityTheory InformationTheory
open scoped Topology ENNReal ComplexConjugate NNReal Real
noncomputable section
namespace QuantumLearning.Stationary.Info.Direct

open Lines Bands Spectrum Wick
open Wick.Readout

variable {ι : Type} [Fintype ι] {M s g G a b : ℝ}

variable {v w : ℝ≥0}

open scoped Classical in
theorem dc_log_floor (x : ℝ) (hx : 0 < x) :
    (√x - 1)^2 ≤ x - 1 - Real.log x := by
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at ht
  linarith [Real.sq_sqrt hx.le]

open scoped Classical in
theorem dc_kl_floor (hv : v ≠ 0) (hw : w ≠ 0) (ha : (v : ℝ) ≤ M) (hb : (w : ℝ) ≤ M) :
    ENNReal.ofReal (((v:ℝ)-w)^2 / (8*M^2)) ≤ klDiv (field v) (field w) := by
  rw [exact_kl hv hw]
  apply ENNReal.ofReal_le_ofReal
  have hw' : 0 < (w:ℝ) := by positivity
  have hm := hw'.trans_le hb
  let x := √((v:ℝ)/w)
  have he : (w:ℝ) * x^2 = v := by
    rw [show x^2 = (v:ℝ)/w from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hw'.ne']
  have ht : ((w:ℝ)*x)^2 ≤ M*M := by
    rw [mul_pow,sq (w:ℝ),mul_assoc,he]
    exact mul_le_mul hb ha v.coe_nonneg hm.le
  have hs : ((w:ℝ)*(x+1))^2 ≤ 4*M^2 := by
    linarith only [ht,sq_nonneg ((w:ℝ)*x-w),mul_le_mul hb hb hw'.le hm.le]
  have hi : (v:ℝ)-w = (x-1) * ((w:ℝ)*(x+1)) := by linarith only [he]
  have hl : (x-1)^2 ≤ (v:ℝ)/w - 1 - Real.log ((v:ℝ)/w) :=
    dc_log_floor _ (by positivity)
  rw [div_le_iff₀ (by positivity),hi,mul_pow]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg M)]

open scoped Classical in
theorem dc_charge_ceiling (hb : 0 < b) (hv : b / 2 ≤ (v : ℝ)) (hw : b / 2 ≤ (w : ℝ)) :
    charge v w ≤ 2*((v:ℝ)-w)^2 / b^2 := by
  have hv' := (half_pos hb).trans_le hv
  have hw' := (half_pos hb).trans_le hw
  rw [charge,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul hv hw (half_pos hb).le hv'.le
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((v:ℝ)-w))]

open scoped Classical in
theorem dc_kl_ceiling (hb : 0 < b) (hv : b / 2 ≤ (v : ℝ)) (hw : b / 2 ≤ (w : ℝ)) :
    klDiv (field v) (field w) ≤ ENNReal.ofReal (2*((v:ℝ)-w)^2 / b^2) := by
  have hv' := (half_pos hb).trans_le hv
  have hw' := (half_pos hb).trans_le hw
  exact (field_price (by exact_mod_cast hv'.ne') (by exact_mod_cast hw'.ne')).trans
    (ENNReal.ofReal_le_ofReal (dc_charge_ceiling hb hv hw))


end QuantumLearning.Stationary.Info.Direct
end

end Papers.quantum_learning_and_measurement
