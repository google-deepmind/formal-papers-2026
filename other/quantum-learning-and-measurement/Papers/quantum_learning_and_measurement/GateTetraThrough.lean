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

public import Papers.quantum_learning_and_measurement.GateTetraEncoding

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two independent calls on the pair and the one-device tester
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

lemma first_wire (W : Mat Port) (x : Port) (f : Space → ℂ) :
    ∑ j, chain W x j * f j = ∑ a : D, ∑ p : Port, W (a,x.2) p * f (p,x.1,a) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (f:=fun a p => W (a,x.2) p * f (p,x.1,a))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp [chain,ite_mul]

lemma last_wire (W : Mat Port) (x : Port) (f : Space → ℂ) :
    ∑ j, f j * (chain W)ᴴ j x = ∑ a : D, ∑ p : Port, f (p,x.1,a) * star (W (a,x.2) p) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (f:=fun a p => f (p,x.1,a) * star (W (a,x.2) p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp [chain,mul_ite]

lemma second_action (W A B : Mat Port) :
    onRegister B (W*A*Wᴴ) = chain W * (A ⊗ₖ B) * (chain W)ᴴ := by
  ext x y
  conv_rhs =>
    rw [Matrix.mul_apply,last_wire]
    simp only [Matrix.mul_apply,first_wire,kroneckerMap_apply]
  rw [onRegister,Matrix.of_apply,Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

lemma output_run (A B : Mat Port) (ρ : Mat Unit) :
    onRegister B (firstRun A ρ) =
      ρ () () • (chain wire * (A ⊗ₖ B) * (chain wire)ᴴ) := by
  rw [two_steps,channel_scale,second_action]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
