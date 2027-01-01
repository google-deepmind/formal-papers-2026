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

public import Papers.quantum_learning_and_measurement.GateTetraChain
public import Papers.quantum_learning_and_measurement.GateTetraValue

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every pure input, isometric memory update and terminal measurement
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {m n : Type} [Fintype m] [Fintype n]

/-- `prepare` is given by `(1 : Mat D) ⊗ₖ v`. -/
def prepare (v : Matrix m D ℂ) : Matrix (D × m) Port ℂ :=
  (1 : Mat D) ⊗ₖ v

lemma prepare_gram (v : Matrix m D ℂ) :
    (prepare v)ᴴ * prepare v = carry D (vᴴ * v) := by
  rw [prepare,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,carry]

/-- `strategy` is given by `(chain A)ᴴ * E g * chain A`. -/
def strategy (A : Matrix (D × n) Port ℂ) (E : Label → Mat (D × n)) (g : Label) :=
  (chain A)ᴴ * E g * chain A

variable [DecidableEq n]

lemma strategy_total (A : Matrix (D × n) Port ℂ) (E : Label → Mat (D × n)) (he : ∑ g, E g = 1) :
    (∑ g, strategy A E g) = (chain A)ᴴ * chain A := by
  simp only [strategy,← Matrix.sum_mul,← Matrix.mul_sum,he,Matrix.mul_one]

theorem circuit_bound [DecidableEq m] (v : Matrix m D ℂ) (hv : (vᴴ * v).trace = 1)
    (T : Matrix (D × n) (D × m) ℂ) (ht : Tᴴ * T = 1) (E : Label → Mat (D × n))
    (hp : ∀ i, (E i).PosSemidef) (he : ∑ g, E g = 1) :
    success (strategy (T * prepare v) E) ≤ optimum := by
  apply success_bound (F:=strategy (T * prepare v) E) (fun i => (hp i).conjTranspose_mul_mul_same _)
  rw [strategy_total _ _ he]
  have h := chain_normal (T * prepare v) 1 zero_le_one _ hv (by
    rw [one_smul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,ht,
      Matrix.one_mul,prepare_gram])
  rwa [one_smul] at h

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
