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

public import Papers.quantum_learning_and_measurement.GateTetraBundle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Path weights survive a query and split additively under recorded operations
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

variable {L M : Type} [Fintype L] [Fintype M]

/-- `mass` is given by `(W * T * Wᴴ).trace`. -/
def mass (W : Matrix L (ListSpace n) ℂ) (T : Mat (ListSpace n)) : ℂ :=
  (W * T * Wᴴ).trace

lemma mass_pair (W : Matrix L (ListSpace n) ℂ) (T : Mat (ListSpace n)) :
    mass W T = ((Wᴴ * W) * T).trace := by
  rw [mass,Matrix.trace_mul_comm,← Matrix.mul_assoc]

lemma mass_lanes (W : Matrix (D × L) (ListSpace n) ℂ) (T : Mat (ListSpace n)) :
    mass W T = (∑ a, lane a W * T * (lane a W)ᴴ).trace := by
  rw [Matrix.trace_sum]
  simp only [mass,Matrix.trace,Fintype.sum_prod_type]
  rfl

lemma mass_after {Z : Fin n → Mat Space} {X : Fin n → Mat Port}
    (h : ∀ j, preceding (Z j) (X j)) (s : Stage (n := n)) (i : Fin n) (k : Bool)
    (hi : s i = beforeCall k) (W : Matrix (D × L) (ListSpace n) ℂ) :
    mass (connect i k W) (logbook Z X (Function.update s i (afterCall k))) =
    mass W (logbook Z X s) := by
  rw [mass_lanes,marginal_wire h s i k hi,mass_lanes]

lemma mass_split {R : Type} [Fintype R] (W : Matrix L (ListSpace n) ℂ)
    (T : Mat (ListSpace n)) (K : R → Matrix M L ℂ) [DecidableEq L]
    (hk : ∑ r, (K r)ᴴ * K r = 1) :
    (∑ r, mass (K r * W) T) = mass W T := by
  simp only [mass_pair,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (K _)ᴴ (K _) (W*T)]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,hk,Matrix.one_mul]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
