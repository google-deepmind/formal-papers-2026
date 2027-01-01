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

public import Papers.quantum_learning_and_measurement.CertFiniteBranch
public import Mathlib.Tactic.Module

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Orthogonal images on the phase-dependent input
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

theorem branch_probe {a b : D} (h : a ≠ b) (z : ℂ) :
    branch a b z * probe a b (-z) = (-z / 3) • probe a b z := by
  have he : probe a b (-z) b () = (Real.sqrt 2 : ℂ)⁻¹ * -z := by
    simp [probe,basis,Matrix.one_apply_ne (Ne.symm h)]
  rw [branch,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,off_apply,he]
  unfold probe
  module

omit [DecidableEq D] in
theorem orthogonal_output {x y : Col D} {c : ℂ}
    (he : A * x = c • y) (ho : pair x y = 0) :
    project x * A * project x = 0 := by
  have hz : xᴴ * (A*x) = 0 := by
    rw [he,Matrix.mul_smul]
    have hxy : xᴴ * y = 0 := by
      ext ⟨⟩ ⟨⟩
      exact ho
    rw [hxy,smul_zero]
  rw [project,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A x,← Matrix.mul_assoc xᴴ,
    hz,Matrix.zero_mul,Matrix.mul_zero]

theorem noise_zero {a b : D} (h : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1) :
    project (probe a b (-z)) * branch a b z * project (probe a b (-z)) = 0 := by
  apply orthogonal_output (branch_probe h z)
  rw [mixed h,map_neg,neg_mul,Complex.conj_mul',hz]
  norm_num

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
