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

public import Papers.quantum_learning_and_measurement.CertFiniteRay

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Four-term polarization for rectangular matrices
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

theorem sum_conj : ∑ j : Colour, conj (phase j) = 0 := by
  simp [Colour,Fin.sum_univ_succ,phase]

theorem sum_conj_sq : ∑ j : Colour, conj (phase j) * conj (phase j) = 0 := by
  simp [Colour,Fin.sum_univ_succ,phase]

/-- `blend` is given by `U + phase j • W`. -/
def blend (U W : Matrix D J ℂ) (j : Colour) := U + phase j • W

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem polar_term (U W : Matrix D J ℂ) (A : Mat D) (j : Colour) :
    conj (phase j) • ((blend U W j)ᴴ * A * (blend U W j)) =
      conj (phase j) • (Uᴴ*A*U + Wᴴ*A*W) +
      (conj (phase j)*conj (phase j)) • (Wᴴ*A*U) + Uᴴ*A*W := by
  simp only [blend,conjTranspose_add,conjTranspose_smul,Complex.star_def,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  rw [phase_unit,mul_comm (conj _) (phase _),phase_unit,one_smul,mul_one]
  abel

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem polar (U W : Matrix D J ℂ) (A : Mat D) :
    ∑ j : Colour, conj (phase j) • ((blend U W j)ᴴ * A * (blend U W j)) =
      (4:ℂ) • (Uᴴ*A*W) := by
  simp only [polar_term,Finset.sum_add_distrib,← Finset.sum_smul,sum_conj,sum_conj_sq,
    zero_smul,zero_add,Finset.sum_const,Finset.card_univ,Colour,Fintype.card_fin]
  norm_cast

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
