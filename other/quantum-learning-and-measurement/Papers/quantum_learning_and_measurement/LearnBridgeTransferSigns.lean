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

public import Papers.quantum_learning_and_measurement.LearnBridgeShift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operator contraction after an arbitrary bounded scalar test
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

variable {I : Type*} [DecidableEq I] [Fintype I] [AddGroup I]

/-- `level` is given by `Real.sqrt ((Fintype.card I : ℝ)⁻¹)`. -/
def level (I : Type*) [Fintype I] := Real.sqrt ((Fintype.card I : ℝ)⁻¹)

omit [DecidableEq I] in
theorem level_pos : 0 < level I := by unfold level; positivity

omit [DecidableEq I] [AddGroup I] in
theorem level_sq : level I ^ 2 = (Fintype.card I : ℝ)⁻¹ := Real.sq_sqrt (by positivity)

/-- `output` is given by `vector (flat (X I)) (fun x => (ContinuousLinearMap.adjoint (shift x)) v)
f`. -/
def output (v : V I) (f : X I → ℝ) :=
  vector (flat (X I)) (fun x => (ContinuousLinearMap.adjoint (shift x)) v) f

theorem output_inner (v w : V I) (f : X I → ℝ) :
    ⟪output v f,w⟫ = (flat (X I)).avg (fun x => f x * ⟪v,shift x w⟫) := by
  rw [output, vector_inner]
  simp only [ContinuousLinearMap.adjoint_inner_left]

theorem output_bound (v : V I) {f : X I → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    ‖output v f‖ ≤ level I * ‖v‖ := by
  let u := output v f
  have hh : (‖u‖ * ‖u‖)^2 ≤ (level I * ‖v‖ * ‖u‖)^2 := by
    rw [← sq, ← real_inner_self_eq_norm_sq]
    change ⟪output v f, u⟫^2 ≤ _
    rw [output_inner, mul_pow, mul_pow, level_sq, ← shift_second]
    refine (Law.avg_square _ _).trans (Law.mono _ fun x => ?_)
    rw [mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa only [sq_abs] using (pow_le_one₀ (abs_nonneg _) (hf x) (n := 2))
  have h₀ : 0 ≤ level I := level_pos.le
  have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hh
  rcases (norm_nonneg u).eq_or_lt with hz | hu
  · change ‖u‖ ≤ _
    rw [← hz]
    positivity
  exact le_of_mul_le_mul_right h hu


end QuantumLearning.ProductTest.Sharp
end

end Papers.quantum_learning_and_measurement
