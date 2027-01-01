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

public import Papers.quantum_learning_and_measurement.CertFiniteWide

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Normalization of a single-column frame including the zero vector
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

variable [Subsingleton J] [Nonempty J]

omit [DecidableEq D] in
theorem ray_sq (V : Matrix D J ℂ) :
    Vᴴ * V = ((‖V‖ ^ 2:ℝ):ℂ) • (1:Mat J) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  let z := (Vᴴ*V) j j
  have he : Vᴴ * V = z • (1:Mat J) := by
    ext a b : 1
    rw [Subsingleton.elim a j,Subsingleton.elim b j,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
  have hz : 0 ≤ z := (posSemidef_conjTranspose_mul_self V).diag_nonneg
  have hr : (z.re:ℂ) = z := Complex.ext rfl (Complex.nonneg_iff.mp hz).2
  have ht := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [he,norm_smul,norm_one,mul_one,← sq,← hr,Complex.norm_of_nonneg
    (Complex.nonneg_iff.mp hz).1] at ht
  rw [he,← ht,hr]

omit [DecidableEq D] in
theorem ray_unit (U V : Matrix D J ℂ) (hu : Uᴴ * U = 1) :
    ∃ R : Matrix D J ℂ, Rᴴ*R=1 ∧ V = (‖V‖:ℂ) • R := by
  by_cases h : V = 0
  · exact ⟨U,hu,by rw [h,norm_zero,Complex.ofReal_zero,zero_smul]⟩
  have hn : (‖V‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
  refine ⟨(‖V‖:ℂ)⁻¹ • V, ?_,(smul_inv_smul₀ hn V).symm⟩
  rw [conjTranspose_smul,Complex.star_def,map_inv₀,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,ray_sq,Complex.ofReal_pow,smul_smul,smul_smul,
    ← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
