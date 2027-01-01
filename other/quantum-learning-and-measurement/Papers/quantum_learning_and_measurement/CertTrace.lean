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

public import Papers.quantum_learning_and_measurement.CertAmplitude

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace loss controls the squared operator displacement

Compression to a unit vector cannot increase the trace of a positive
matrix. The contraction assumption accounts for the remaining energy.
-/

open Matrix QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.Certification
open Phase.UnitaryMemory

variable {k : Type} [Fintype k] [DecidableEq k] {C : Mat k}

lemma vector_complement (x : Ket k) (hx : ‖x‖ = 1) : (1 - outerKet x).PosSemidef := by
  have he : outerKet x * outerKet x = outerKet x := by
    have hp : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    rw [outerKet, Matrix.vecMulVec_mul_vecMulVec, hp, one_smul]
  have h := posSemidef_conjTranspose_mul_self (1 - outerKet x)
  rw [conjTranspose_sub, conjTranspose_one, (outer_positive x).isHermitian.eq,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub _ 1, Matrix.mul_one, he, sub_self,
    sub_zero] at h
  exact h

theorem operator_sq_trace (A : Mat k) : ‖A‖ ^ 2 ≤ (Aᴴ * A).trace.re := by
  have hp := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1
  have h : ‖A‖ ≤ Real.sqrt (Aᴴ * A).trace.re := by
    apply channel_norm_of_unit (Real.sqrt_nonneg _)
    intro x hx
    have hq := (Complex.nonneg_iff.mp
      ((vector_complement x hx).mul_mul_conjTranspose_same A).trace_nonneg).1
    have he : A * outerKet x * Aᴴ = outerKet (act A x) := by
      simp only [outerKet, act, WithLp.ofLp_toLp, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.star_mulVec]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, he, Matrix.trace_sub, outer_normal,
      Complex.sub_re, Complex.ofReal_re, Matrix.trace_mul_comm] at hq
    exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hq)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hp)

theorem contraction_trace (hc : ‖C‖ ≤ 1) :
    (Cᴴ * C).trace.re ≤ (Fintype.card k : ℝ) := by
  obtain ⟨D,hd⟩ := complement_factor C
  have he := congrArg (fun M : Mat k => M.trace.re) hd
  simp only [Matrix.trace_add, Complex.add_re, Matrix.trace_smul, Matrix.trace_one,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.natCast_re] at he
  have hp := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self D).trace_nonneg).1
  exact (le_add_of_nonneg_right hp).trans (he.le.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)))

theorem contraction_loss (hc : ‖C‖ ≤ 1) : ‖1 - C‖ ^ 2 ≤ 2 * (1 - C).trace.re := by
  have h := operator_sq_trace (1 - C)
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub Cᴴ, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_one, Matrix.trace_conjTranspose,
    Complex.star_def, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    Complex.conj_re, Complex.natCast_re] at h
  rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re]
  linarith only [h,contraction_trace hc]


end Phase.Certification

end

end Papers.quantum_learning_and_measurement
