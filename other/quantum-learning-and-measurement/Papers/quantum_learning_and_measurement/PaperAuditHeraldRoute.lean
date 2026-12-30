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

public import Papers.quantum_learning_and_measurement.PaperAuditHeraldMixer
public import Papers.quantum_learning_and_measurement.PaperAuditHeraldCubes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three uses of the same gate in a fixed order
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `ket` is given by `fun i => M i.1 i.2`. -/
def ket (M : Mat D) : Port → ℂ := fun i => M i.1 i.2
/-- `oracle` is given by `gate g ⊗ₖ (1:Mat D)`. -/
def oracle (g : Label) : Mat Port := gate g ⊗ₖ (1:Mat D)

lemma valid_oracle (g : Label) : (oracle g)ᴴ * oracle g = 1 := by
  rw [oracle,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,gate_valid,
    Matrix.one_mul,one_kronecker_one]

lemma traverse (g : Label) (M : Mat D) : oracle g *ᵥ ket M = ket (gate g * M) := by
  ext ⟨i,j⟩
  simp [oracle,ket,mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply]

lemma transpose_action (M : Mat D) : exchange *ᵥ ket M = ket Mᵀ := by
  ext ⟨i,j⟩
  simp [ket,exchange,mulVec,dotProduct,ite_mul]

lemma interchange (M : Mat D) :
    mix *ᵥ ket M = direct • ket M + rotated • ket Mᵀ := by
  rw [mix,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,transpose_action]

lemma actual_inverse (g : Label) : gate g * (gate g)ᵀ = 1 := by
  have ht : (gate g)ᵀ = (gate g)ᴴ := by ext i j; simp [gate]
  rw [ht]
  exact mul_eq_one_comm.mp (gate_valid g)

/-- `experiment` is given by `oracle g *ᵥ (oracle g *ᵥ (mix *ᵥ (oracle g *ᵥ ket bell)))`. -/
def experiment (g : Label) :=
  oracle g *ᵥ (oracle g *ᵥ (mix *ᵥ (oracle g *ᵥ ket bell)))

lemma experiment_eq (g : Label) :
    experiment g = (f : ℂ) •
      (direct • ket (gate g * gate g * gate g) + rotated • ket (gate g)) := by
  have hi : ket bell = (f : ℂ) • ket 1 := rfl
  simp only [experiment,hi,mulVec_smul,traverse,Matrix.mul_one,interchange,mulVec_add,
    actual_inverse,← Matrix.mul_assoc]

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
