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

public import Papers.quantum_learning_and_measurement.LearnBridgeWickDetectors

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The linear output functional of a signed diagonal experiment
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout
namespace Setup
open Calibration Control.Readout InnerProductSpace


variable {G : ℝ} {α : Type} [Fintype α] [DecidableEq α]
    (S : Setup ι α G) (P : Spectrum ι M)

open scoped Classical in
/-- `expectation` in the linear output functional of a signed diagonal experiment. -/
def expectation : Operator (Levels α) →ₗ[ℂ] ℂ where
  toFun B := ∑ a, ∑ b, inner ℂ (S.paths.state a) (B (S.paths.state b)) * S.vis P a b
  map_add' B C := by simp [inner_add_right,add_mul,sum_add_distrib]
  map_smul' z B := by
    simp only [smul_apply,inner_smul_right,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

open scoped Classical in
theorem expectation_test : S.expectation P S.receiver.observe = S.receiver.response P := by
  rw [S.paths.response]
  change (∑ a, ∑ b, S.paths.gram a b * S.vis P a b) = _
  simp only [S.vis_exp]
  rfl

open scoped Classical in
theorem expectation_one : S.expectation P 1 = 1 := by
  change (∑ a, ∑ b, inner ℂ (S.prepare a • basis a) (S.prepare b • basis b) *
    S.vis P a b) = _
  refine Eq.trans (b := ∑ a, (↑(‖S.prepare a‖^2) : ℂ)) ?_ ?_
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · rw [S.vis_diag,mul_one,inner_self_eq_norm_sq_to_K,norm_smul]
      simp [basis]
    · intro j _ hj
      rw [inner_smul_left,inner_smul_right,basis_left,basis_apply]
      simp [Ne.symm hj]
    simp
  rw [← Complex.ofReal_sum,S.prepared,Complex.ofReal_one]

open scoped Classical in
theorem expectation_event {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (A : Levels α →L[ℂ] F) (hA : ‖A‖ ≤ 1) :
    S.expectation P (effect A) = (S.receiver.observeEvent A hA).response P := by
  let U : (S.receiver.observeEvent A hA).Paths α :=
    ⟨S.paths.state,S.paths.path,S.paths.input,S.paths.eigen⟩
  rw [U.response]
  change (∑ a, ∑ b, U.gram a b * S.vis P a b) = _
  simp only [S.vis_exp]
  rfl


end Setup
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
