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

public import Papers.quantum_learning_and_measurement.LearnBridgeKetProduct
public import Papers.quantum_learning_and_measurement.LearnBridgeAntidiagonal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Born weights of the joint controlled Dyson evolution
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a} {K : Letters q} {J : Letters p}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open UniformSpace
open scoped TensorProduct ComplexConjugate

namespace Setting

variable (S : Setting H G)

/-- `accepted` is given by `∑' n, S.vectorLayer T M n`. -/
def accepted (T : ℝ) (M : Bath E a) : Joint E G :=
  ∑' n, S.vectorLayer T M n

/-- `born` is given by `‖S.accepted T M‖^2`. -/
def born (T : ℝ) (M : Bath E a) : ℝ :=
  ‖S.accepted T M‖^2

theorem born_nonneg (T : ℝ) (M : Bath E a) : 0 ≤ S.born T M := sq_nonneg _

theorem vector_summable (ha : 0 ≤ a) (hT : 0 ≤ T) (M : Bath E a) :
    Summable (fun n => ‖S.vectorLayer T M n‖) :=
  (majorant_sum 1 (3*a*T)).summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (S.vectorLayer_bound ha hT M)

theorem accepted_sum (ha : 0 ≤ a) (hT : 0 ≤ T) (M : Bath E a) :
    HasSum (S.vectorLayer T M) (S.accepted T M) :=
  (S.vector_summable ha hT M).of_norm.hasSum

theorem born_response (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) :
    (S.born T M : ℂ) = S.weight.response T M := by
  have hh := inner_series (S.vector_summable ha.le hT M)
  simp_rw [S.layer_pair ha] at hh
  rw [inner_self_eq_norm_sq_to_K] at hh
  unfold born accepted
  rw [Complex.ofReal_pow]
  exact hh

theorem born_difference (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    |S.born T M - S.born T N| = ‖S.weight.response T M - S.weight.response T N‖ := by
  rw [← S.born_response ha hT, ← S.born_response ha hT, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem born_truncation (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    Truncation T M N |S.born T M - S.born T N| := by
  rw [S.born_difference ha hT]
  exact S.weight.truncation ha hT M N

end Setting


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
