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

public import Papers.quantum_learning_and_measurement.CertFiniteBlend

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A normalized phase term retains half the off-diagonal norm
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open UnitaryMemory
open QuantumLearning.Block.Lower (traceNorm trace_dual traceNorm_nonneg)
open scoped Matrix InnerProductSpace
variable {D : Type} [Fintype D] [DecidableEq D]

variable {A Y X : Mat D}

open QuantumLearning.CombFactor (Ket act)
variable {κ : Type} [Fintype κ]

variable {T J : Type} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

variable {F : Matrix D T ℂ}
open Module (finrank)
open QuantumLearning.CombFactor (act_mul)

variable {U W : Matrix D J ℂ}

omit [DecidableEq D] in
theorem polar_norm (U W : Matrix D J ℂ) (A : Mat D) :
    4 * ‖Uᴴ*A*W‖ ≤ ∑ j, ‖(blend U W j)ᴴ * A * blend U W j‖ := by
  have hh := norm_sum_le (Finset.univ : Finset Colour)
    fun j => conj (phase j) • ((blend U W j)ᴴ * A * blend U W j)
  rw [polar] at hh
  simpa only [norm_smul,Complex.norm_conj,phase_norm,one_mul,Complex.norm_ofNat] using hh

omit [DecidableEq D] in
theorem normalize_eval (R : Matrix D J ℂ) (A : Mat D) (t : ℝ) :
    ‖((t:ℂ) • R)ᴴ * A * ((t:ℂ) • R)‖ = t^2 * ‖Rᴴ*A*R‖ := by
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,norm_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,← mul_assoc,← sq,sq_abs]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
