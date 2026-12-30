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

public import Papers.quantum_learning_and_measurement.CertFinitePolar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact average energy of a polarized vector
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

omit [DecidableEq D] [DecidableEq J] [Fintype J] in
theorem blend_total (U W : Matrix D J ℂ) :
    ∑ j, (blend U W j)ᴴ * blend U W j = (4:ℂ) • (Uᴴ * U + Wᴴ * W) := by
  have hs : ∑ j : Colour, phase j = 0 := by simp [Colour,Fin.sum_univ_succ,phase]
  simp only [blend,conjTranspose_add,conjTranspose_smul,Complex.star_def,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul,phase_unit,one_smul,
    Finset.sum_add_distrib,← Finset.sum_smul,hs,sum_conj,zero_smul,add_zero,zero_add]
  simp only [Finset.sum_const,Finset.card_univ,Colour,Fintype.card_fin]
  norm_cast

omit [DecidableEq D] in
theorem blend_power [Nonempty J] [Subsingleton J] (hu : Uᴴ * U = 1) (hw : Wᴴ * W = 1) :
    ∑ j, ‖blend U W j‖^2 = 8 := by
  have he := blend_total U W
  simp only [hu,hw,ray_sq,← Finset.sum_smul] at he
  obtain ⟨j⟩ := ‹Nonempty J›
  have hi := congrArg (fun M : Mat J => M j j) he
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,Matrix.add_apply,smul_eq_mul,mul_one] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,hi]
  norm_num

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
