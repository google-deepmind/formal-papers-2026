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

public import Papers.quantum_learning_and_measurement.DustFocusCalculus

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The logarithmic derivative of the determinant in dimension two
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {J V K : ℝ → Mat} {B : Mat}

/-- `rate` is given by `V s * (J s)⁻¹`. -/
def rate (J V : ℝ → Mat) (s : ℝ) := V s * (J s)⁻¹

theorem log_rate (h : HasDerivAt J B t) (d : 0 < (J t).det) :
    HasDerivAt (fun u => Real.log (J u).det) (trace (B*(J t)⁻¹)) t := by
  have det : HasDerivAt (fun u => (J u).det)
      (B 0 0 * J t 1 1 + J t 0 0 * B 1 1 - (B 0 1 * J t 1 0 + J t 0 1 * B 1 0)) t := by
    simp_rw [Matrix.det_fin_two]
    exact ((entry_rate h 0 0).fun_mul (entry_rate h 1 1)).sub
      ((entry_rate h 0 1).fun_mul (entry_rate h 1 0))
  convert det.log d.ne' using 1
  simp [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two,Matrix.trace,
    Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem cancelR {M : Mat} (h : 0 < M.det) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h.ne')

theorem cancelL {M : Mat} (h : 0 < M.det) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h.ne')

theorem flow_rate (h : HasDerivAt J (V t) t)
    (hv : HasDerivAt V (B * J t) t) (d : 0 < (J t).det) :
    HasDerivAt (rate J V) (B - rate J V t * rate J V t) t := by
  have he := hv.fun_mul (inverse_rate h d)
  change HasDerivAt (fun s => V s * (J s)⁻¹) _ _
  convert he using 1 <;> try rfl
  unfold rate
  simp only [mul_assoc,cancelR d,mul_one,mul_neg,sub_eq_add_neg]

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
