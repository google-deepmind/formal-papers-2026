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

public import Papers.quantum_learning_and_measurement.LearnBridgeLocalMaps

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# First-order commutator and anticommutator identities
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {u v : ℕ → Op E} {D D' : Op E}

/-- `put` is given by `if s then X*D else D*X`. -/
def put (s : Bool) (D X : Op E) := if s then X*D else D*X

omit [CompleteSpace E] in
theorem half_double (A : Op E) : (2:ℂ)⁻¹ • (A+A) = A := by
  rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem linear_sandwich (hu : Jet u D) (hv : Jet v D')
    (hd : ContinuousLinearMap.adjoint D = D) (X : Op E) :
    sandwich u v 1 X = Complex.I • (D * X - X * D') := by
  rw [sandwich_one hu.1 hv.1, hv.2, hu.linear hd, mul_smul_comm,
    smul_mul_assoc, neg_smul, smul_sub]
  abel

theorem linear_quadrature (hu : Jet u D) (hd : ContinuousLinearMap.adjoint D = D)
    (X : Op E) : quadrature u 1 X = D*X + X*D := by
  have hd' : ContinuousLinearMap.adjoint (-D) = -D := by rw [map_neg,hd]
  rw [quadrature, mean_apply, phase_apply, phase_apply,
    linear_sandwich hu.reflected hu hd', linear_sandwich hu hu.reflected hd,
    smul_smul, smul_smul, neg_mul Complex.I, Complex.I_mul_I, neg_neg, one_smul,
    neg_one_smul, neg_mul, mul_neg]
  have he : -(- (D*X) - X*D) = D*X + X*D := by abel
  rw [he, sub_neg_eq_add, half_double]

theorem linear_instrument (s : Bool) (hu : Jet u D) (hd : ContinuousLinearMap.adjoint D = D)
    (X : Op E) : instrument s u 1 X = put s D X := by
  rw [instrument, mean_apply, phase_apply, linear_sandwich hu hu hd,
    linear_quadrature hu hd, smul_smul]
  cases s with
  | false =>
    rw [weightZ, ite_eq_right (by decide : false ≠ true), neg_mul, Complex.I_mul_I, neg_neg,
        one_smul,
      show D*X-X*D+(D*X+X*D) = D*X+D*X by abel, half_double]
    rfl
  | true =>
    rw [weightZ, ite_eq_left rfl, Complex.I_mul_I, neg_one_smul,
      show -(D*X-X*D)+(D*X+X*D) = X*D+X*D by abel, half_double]
    rfl

theorem linear_selected (s : Bool) (hu : Jet u D) (hd : ContinuousLinearMap.adjoint D = D)
    (X : Op E) : selected s u 1 X = put s D X := by
  have hd' : ContinuousLinearMap.adjoint (-D) = -D := by rw [map_neg,hd]
  rw [selected, mean_apply, phase_apply, linear_instrument s hu hd,
    linear_instrument s hu.reflected hd', neg_one_smul]
  have he : put s (-D) X = -put s D X := by cases s <;> simp [put]
  rw [he, neg_neg, half_double]


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
