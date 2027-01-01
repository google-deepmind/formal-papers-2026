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

public import Papers.quantum_learning_and_measurement.DustFocusBalance
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The trace of a positive contribution is a squared matrix norm
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Focus

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Operator

variable {T t : ℝ} {S : Mat} {K L : ℝ → Mat} (p : Path T S K)

/-- `linearTest` is given by `trMap.comp (ContinuousLinearMap.mulLeftRight ℝ Mat A (Aᵀ*B))`. -/
def linearTest (A B : Mat) : Mat →L[ℝ] ℝ :=
  trMap.comp (ContinuousLinearMap.mulLeftRight ℝ Mat A (Aᵀ*B))

theorem linear_test (A B Z : Mat) :
    linearTest A B Z = trace (A*Z*Aᵀ*B) := by
  change trace (A*Z*(Aᵀ*B)) = _
  rw [← mul_assoc]

theorem test_integral (h : t ∈ Icc 0 T) (B : Mat) :
    trace (H p t * B) = ∫ u in t..T, trace (p.J t * axes p u * (p.J t)ᵀ * B) := by
  have he := (linearTest (p.J t) B).intervalIntegral_comp_comm (axes_integral p h)
  unfold H future
  simp_rw [← linear_test]
  exact he.symm

theorem test_cont {A B : Mat} :
    ContinuousOn (fun u => trace (A * axes p u * Aᵀ * B)) (Icc 0 T) := by
  simp_rw [← linear_test]
  exact (linearTest A B).continuous.comp_continuousOn (axes_cont p)

theorem square_nonneg (A : Mat) : 0 ≤ trace (A*Aᵀ) := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem square_strict {A : Mat} (ha : A ≠ 0) : 0 < trace (A*Aᵀ) := by
  apply lt_of_le_of_ne (square_nonneg A)
  rw [ne_eq,eq_comm,← conjTranspose_eq_transpose_of_trivial,
    Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
  exact ha

theorem gram_form (A X B : Mat) :
    trace (A*(X*Xᵀ)*Aᵀ*(B*Bᵀ)) =
    trace ((Bᵀ*A*X)*(Bᵀ*A*X)ᵀ) := by
  rw [← mul_assoc _ B Bᵀ,trace_mul_comm _ Bᵀ,transpose_mul,transpose_mul,transpose_transpose]
  simp only [mul_assoc]

theorem strictly_weighted (ht : t ∈ Ico 0 T) {B : Mat} (hb : B ≠ 0) :
    0 < trace (H p t * (B*Bᵀ)) := by
  have h := Ico_subset_Icc_self ht
  rw [test_integral p h]
  apply intervalIntegral.integral_pos ht.2
    ((test_cont p).mono (Icc_subset_Icc_left ht.1))
  · intro u _
    rw [axes,gram_form]
    exact square_nonneg _
  · refine ⟨t,left_mem_Icc.mpr ht.2.le,?_⟩
    rw [normalized_axes p h,one_mul]
    exact square_strict hb

end QuantumLearning.Receiver.Grain.Focus


end

end Papers.quantum_learning_and_measurement
