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

public import Papers.quantum_learning_and_measurement.LearnBridgeReadoutGram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Born probabilities and comparison with the receiver distance
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α] [DecidableEq α]

namespace Setup

variable (D : Setup ι α G) (P : Spectrum ι M)
open scoped ComplexOrder

theorem response_nonneg : 0 ≤ D.receiver.response P := by
  rw [D.response]
  refine (exp_pos (fun a => (D.profile a).shift P D.strength)
    (fun a => D.weight a * Complex.exp (-(D.profile a).phase P D.strength))).trans_eq ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [D.vis_eq,map_mul]
  ring

omit [DecidableEq α] in
theorem vis_norm (a b : α) : ‖D.vis P a b‖ =
    Real.exp (-‖(D.profile a).shift P D.strength - (D.profile b).shift P D.strength‖^2 / 2) := by
  rw [vis,Complex.norm_exp,Complex.add_re,Complex.sub_re,Complex.neg_re,
    Complex.conj_re,Path.phase_re,Path.phase_re,norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
  congr 1
  ring

omit [DecidableEq α] in
theorem vis_bound (a b : α) : ‖D.vis P a b‖ ≤ 1 := by
  rw [D.vis_norm,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two

omit [DecidableEq α] in
theorem weight_bound : (∑ i, ‖D.weight i‖)^2 ≤ 1 := by
  simp only [weight,norm_mul,Complex.norm_conj]
  exact (sum_mul_sq_le_sq_mul_sq _ (fun i => ‖D.prepare i‖) (fun i => ‖D.detect i‖)).trans_eq
    (by rw [D.prepared,D.detected,one_mul])

theorem norm_response : ‖D.receiver.response P‖ ≤ 1 := by
  rw [D.response]
  refine (norm_sum_le _ _).trans (le_trans ?_ D.weight_bound)
  rw [sq,sum_mul]
  refine sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (by positivity) (D.vis_bound _ _ _)

/-- `probability` is given by `(D.receiver.response P).re`. -/
def probability := (D.receiver.response P).re

theorem nonneg_probability : 0 ≤ D.probability P :=
  (Complex.nonneg_iff.mp (D.response_nonneg P)).1

theorem probability_le : D.probability P ≤ 1 :=
  (Complex.re_le_norm _).trans (D.norm_response P)

theorem probability_eq : (D.probability P : ℂ) = D.receiver.response P := by
  apply Complex.ext
  · rfl
  exact (Complex.nonneg_iff.mp (D.response_nonneg P)).2

theorem probability_diff (Q : Spectrum ι M) :
    |D.probability P - D.probability Q| ≤ metric G P Q := by
  have h := D.receiver.le_metric P Q
  rw [← D.probability_eq,← D.probability_eq,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] at h
  exact h


end Setup
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
