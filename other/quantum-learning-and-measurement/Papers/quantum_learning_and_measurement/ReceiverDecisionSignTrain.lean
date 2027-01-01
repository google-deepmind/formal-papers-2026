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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignOffset

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The pair of configurations implements an affine, common-control protocol
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pulse_affine (a : E → ℝ) (r : E →ₗ[ℝ] ℝ) : AffineDrive (pulse a r) := by
  constructor
  · intro x h t v
    apply qubit_ext <;> simp only [pulse,gen_apply,map_add,map_sub,
      PiLp.add_apply,ket_zero,ket_one,Complex.ofReal_add,Complex.ofReal_sub] <;> ring
  · intro t x h u v
    change |r (x+u • h) - r (x+v • h)| = |u-v| * |r (x+h) - r x|
    rw [map_add,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      add_sub_cancel_left,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  · exact fun _ _ _ _ => abs_nonneg _

theorem affine_pulse {a : E → ℝ} {c : E → E → ℝ}
    (h : AffineRun E Qubit (fun x => rotated (a x)) c) (r : E →ₗ[ℝ] ℝ) :
    AffineRun E Qubit (fun x => rotated (a x + r x)) (fun x y => c x y + |r x-r y|) := by
  have h0 : AffineRun E Qubit (fun x => (pulse a r).state x 0) c := by simpa [pulse] using h
  simpa [pulse,cost,intervalIntegral.integral_const] using
    AffineRun.expose (pulse a r) (pulse_affine a r) h0

theorem affine_train {ι : Type*} (r : ι → E →ₗ[ℝ] ℝ) (s : Finset ι) :
    AffineRun E Qubit (fun x => rotated (∑ i ∈ s, r i x))
      (fun x y => ∑ i ∈ s, |r i x-r i y|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply AffineRun.start
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [qubit_norm,rotated,ket_zero,ket_one]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,add_comm (r j _),add_comm |r j _-r j _|]
    exact affine_pulse ih (r j)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
