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

public import Papers.quantum_learning_and_measurement.ParityGateWire

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Marginals of the laboratory after one call
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ} {c : ℂ}

variable {L M : Type} [Fintype L] [Fintype M]

omit [Fintype L] in
lemma through_two {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding c (Z j) (X j)) (s : Stage (n := n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) (a b : D) :
    (∑ r : D, (lane a W * pull (attach i k r a)) *
      logbook c Z X (Function.update s i (afterCall k)) *
      (lane b W * pull (attach i k r b))ᴴ) =
    if a=b then lane a W * logbook c Z X s * (lane b W)ᴴ else 0 := by
  let Y := logbook c Z X (Function.update s i (afterCall k))
  have he (r : D) : (lane a W * pull (attach i k r a)) * Y *
      (lane b W * pull (attach i k r b))ᴴ =
      lane a W * (pull (attach i k r a) * Y * (pull (attach i k r b))ᴴ) * (lane b W)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  dsimp only [Y] at he
  simp_rw [he]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  rw [through_port h s i k hi]
  split <;> simp

omit [Fintype L] in
lemma marginal_wire {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding c (Z j) (X j)) (s : Stage (n := n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) :
    (∑ r, lane r (connect i k W) * logbook c Z X (Function.update s i (afterCall k)) *
      (lane r (connect i k W))ᴴ) =
    ∑ a, lane a W * logbook c Z X s * (lane a W)ᴴ := by
  simp only [lane_connect,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [through_two h s i k hi]
  simp

end QuantumLearning.SwitchParity


end

end Papers.quantum_learning_and_measurement
