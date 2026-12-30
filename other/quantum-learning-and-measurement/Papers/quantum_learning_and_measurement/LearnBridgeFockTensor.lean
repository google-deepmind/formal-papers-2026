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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockEquation
public import Papers.quantum_learning_and_measurement.LearnBridgeSendOperator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Amplifying a field through the control tensor factor
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}
open QuantumLearning.Control.Setting
open QuantumLearning.Control.Readout (sendL send_le atom_eq)

omit [CompleteSpace H] in
theorem tensor_mul (A C : Op E) (B D : Op H) :
    action A B * action C D = action (A*C) (B*D) := by
  apply Joint.ext
  intro x u
  change action A B (action C D (atom x u)) = _
  rw [action_atom,action_atom,action_atom]
  rfl

theorem tensor_adjoint (A : Op F) (B : Op H) :
    star (action A B) = action (star A) (star B) := by
  apply Joint.ext
  intro x u
  apply atom_eq
  intro y v
  change inner ℂ (atom y v) ((action A B).adjoint (atom x u)) =
    inner ℂ (atom y v) (action A.adjoint B.adjoint (atom x u))
  rw [ContinuousLinearMap.adjoint_inner_right,action_atom,action_atom,
    atom_inner,atom_inner,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- `amplify` in amplifying a field through the control tensor factor. -/
def amplify : Op E →L[ℂ] Op (Joint E H) :=
  LinearMap.mkContinuous
    { toFun := fun A => action A 1
      map_add' := by
        intro A B
        apply Joint.ext
        intro x u
        simp only [add_apply,action_atom,add_atom]
      map_smul' := by
        intro c A
        apply Joint.ext
        intro x u
        simp only [RingHom.id_apply,smul_apply,action_atom,smul_atom] } 1
    (by
      intro A
      rw [one_mul]
      exact (action_bound A (1 : Op H)).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le))

omit [CompleteSpace H] in
theorem amplify_norm (A : Op E) : ‖amplify (H := H) A‖ ≤ ‖A‖ :=
  (action_bound A (1 : Op H)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

omit [CompleteSpace H] in
theorem tensor_factors (A : Op E) (B : Op H) :
    action A B = amplify A * sendL B := by
  change action A B = action A 1 * action 1 B
  rw [tensor_mul,one_mul,mul_one]

omit [CompleteSpace H] in
theorem tensor_measurable {A : ℝ → Op E} {B : ℝ → Op H}
    (hA : StronglyMeasurable A) (hB : StronglyMeasurable B) :
    StronglyMeasurable (fun t => action (A t) (B t)) := by
  simp_rw [tensor_factors]
  exact (amplify.continuous.comp_stronglyMeasurable hA).mul
    (sendL.continuous.comp_stronglyMeasurable hB)


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
