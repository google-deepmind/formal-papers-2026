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

public import Papers.quantum_learning_and_measurement.CombFactorTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace norm of a Hermitian matrix

For all state and Choi differences the dual definition is exactly the
sum of absolute eigenvalues. No choice of tester dimension is involved.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

variable {A : Type} [Fintype A] [DecidableEq A] {U M : Matrix A A ℂ}

theorem Isometric.square_adjoint (h : Isometric U) : Isometric Uᴴ := by
  rw [Isometric, conjTranspose_conjTranspose, mul_eq_one_comm]
  exact h

omit [DecidableEq A] in
theorem trace_pullback {B : Type} [Fintype B] (W : Matrix B A ℂ)
    (X : Matrix B B ℂ) (M : Matrix A A ℂ) :
    trace (X * (W * M * Wᴴ)) = trace ((Wᴴ * X * W) * M) := by
  rw [← Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem traceNorm_congr_le (h : Isometric U) (M : Matrix A A ℂ) :
    traceNorm (U * M * Uᴴ) ≤ traceNorm M := by
  apply traceNorm_le
  intro X hx
  rw [trace_pullback]
  exact ((h.square_adjoint.contracts.mul hx).mul h.contracts).le_traceNorm M

theorem traceNorm_congr (h : Isometric U) (M : Matrix A A ℂ) :
    traceNorm (U * M * Uᴴ) = traceNorm M := by
  apply le_antisymm (traceNorm_congr_le h M)
  have he := traceNorm_congr_le h.square_adjoint (U * M * Uᴴ)
  rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.mul_assoc, h, Matrix.mul_one] at he
  exact he

omit [DecidableEq A] in
theorem traceNorm_smul_le (c : ℂ) (M : Matrix A A ℂ) :
    traceNorm (c • M) ≤ ‖c‖ * traceNorm M := by
  classical
  apply traceNorm_le
  intro X hx
  rw [Matrix.mul_smul, trace_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hx.le_traceNorm M) (norm_nonneg _)

/-- `signMatrix` is given by `diagonal (fun i => if 0 ≤ v i then 1 else -1)`. -/
def signMatrix (v : A → ℝ) : Matrix A A ℂ :=
  diagonal (fun i => if 0 ≤ v i then 1 else -1)

theorem sign_isometric (v : A → ℝ) : Isometric (signMatrix v) := by
  rw [Isometric, signMatrix]
  ext i j
  rw [mul_diagonal, conjTranspose_apply]
  by_cases h : i = j
  · subst j
    by_cases h' : 0 ≤ v i <;> simp [h']
  · simp [h,Ne.symm h]

theorem traceNorm_diagonal (v : A → ℝ) :
    traceNorm (diagonal (fun i => (v i : ℂ))) = ∑ i, |v i| := by
  apply le_antisymm
  · apply traceNorm_le
    intro X hx
    rw [trace]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum (fun i _ => ?_)
    rw [diag_apply, mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx.entry i i)
  · have he := (sign_isometric v).contracts.le_traceNorm
      (diagonal (fun i => (v i : ℂ)))
    have h : trace (signMatrix v * diagonal (fun i => (v i : ℂ))) =
        ↑(∑ i, |v i| : ℝ) := by
      rw [trace, Complex.ofReal_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [diag_apply, mul_diagonal, signMatrix, diagonal_apply_eq]
      by_cases h' : 0 ≤ v i
      · simp [h', abs_of_nonneg]
      · simp [h', abs_of_neg (lt_of_not_ge h')]
    rw [h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)] at he
    exact he

theorem traceNorm_spectral (h : M.IsHermitian) : traceNorm M = ∑ i, |h.eigenvalues i| := by
  let W : Matrix A A ℂ := h.eigenvectorUnitary
  have hw : Isometric W := h.eigenvectorUnitary.property.1
  have he : M = W * diagonal (fun i => (h.eigenvalues i : ℂ)) * Wᴴ := by
    exact h.spectral_theorem
  conv_lhs => rw [he, traceNorm_congr hw, traceNorm_diagonal]

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
