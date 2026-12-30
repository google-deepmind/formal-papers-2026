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

public import Papers.quantum_learning_and_measurement.CertFiniteSuperpose

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An affine family of noise branches
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

/-- `off` is given by `(2:ℂ) • Matrix.single a b 1`. -/
def off (a b : D) : Mat D := (2:ℂ) • Matrix.single a b 1

/-- `branch` is given by `(3:ℂ)⁻¹ • (z • 1 + off a b)`. -/
def branch (a b : D) (z : ℂ) : Mat D := (3:ℂ)⁻¹ • (z • 1 + off a b)

theorem branch_norm (a b : D) {z : ℂ} (hz : ‖z‖ = 1) : ‖branch a b z‖ ≤ 1 := by
  have h1 : ‖z • (1:Mat D)‖ ≤ 1 := by
    rw [norm_smul,hz,one_mul]; exact echo_op_unitary (by simp)
  have h2 : ‖off a b‖ ≤ 2 := by
    rw [off,norm_smul]
    norm_num
    linarith only [norm_entry_test a b]
  have ht := norm_add_le_of_le h1 h2
  rw [branch,norm_smul]
  norm_num
  linarith only [ht]

theorem probe_unit {a b : D} (h : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1) :
    weight (probe a b z) = 1 := by
  rw [weight,mixed h,Complex.conj_mul',hz]
  norm_num

theorem probe_zero {a b : D} (h : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1) :
    project (probe a b (-z)) * project (probe a b z) = 0 := by
  apply outer_zero
  rw [mixed h,map_neg,neg_mul,Complex.conj_mul',hz]
  norm_num

theorem off_apply (a b : D) (u : Col D) :
    off a b * u = (2*u b ()) • basis a := by
  ext i ⟨⟩
  by_cases h : i = a
  · subst i
    simp [off, Matrix.mul_apply, Matrix.single_apply,basis]
  · simp [off, Matrix.mul_apply,
      basis, Ne.symm h, Matrix.one_apply_ne h]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
