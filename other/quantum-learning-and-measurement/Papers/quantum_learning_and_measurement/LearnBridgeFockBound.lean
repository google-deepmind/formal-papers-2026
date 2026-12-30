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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockCutoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Operator bound for the cutoff field
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

theorem down_bound (n : ℕ) (f : E) : ‖down n f‖ ≤ √(n+1:ℝ)*‖f‖ := by
  rw [down,ContinuousLinearMap.adjoint.norm_map]
  exact up_bound _ _

theorem lower_square (k : ℕ) (f : E) (u : Space E) :
    ‖lowerOp k f u‖^2 = ∑ n ∈ range k, ‖down n f (u (n+1))‖^2 := by
  rw [lower_apply]
  simpa [put] using lp.norm_sum_single (E := Grade E) (p := 2) (by simp)
    (fun n => down n f (u (n+1))) (range k)

theorem norm_tail (k : ℕ) (u : Space E) : ∑ n ∈ range k, ‖u (n+1)‖^2 ≤ ‖u‖^2 := by
  have hh : ∑ n ∈ range (k+1), ‖u n‖^2 ≤ ‖u‖^2 := by
    simpa using lp.sum_rpow_le_norm_rpow (by simp) u (range (k+1))
  rw [sum_range_succ'] at hh
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hh

theorem lower_bound (k : ℕ) (f : E) : ‖lowerOp k f‖ ≤ √(k:ℝ)*‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [lower_square,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_tail k u) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have ht : (n:ℝ)+1 ≤ k := by exact_mod_cast (mem_range.mp hn)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((down n f).le_of_opNorm_le
    ((down_bound n f).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ht) (norm_nonneg _))) _) _

theorem raise_bound (k : ℕ) (f : E) : ‖raiseOp k f‖ ≤ √(k:ℝ)*‖f‖ := by
  rw [← ContinuousLinearMap.adjoint.norm_map (raiseOp k f)]
  exact lower_bound k f

/-- `field` is given by `raiseOp k f + lowerOp k f`. -/
def field (k : ℕ) (f : E) := raiseOp k f + lowerOp k f

theorem field_bound (k : ℕ) (f : E) : ‖field k f‖ ≤ 2 * √(k:ℝ)*‖f‖ := by
  rw [two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (raise_bound _ _) (lower_bound _ _))

theorem field_self (k : ℕ) (f : E) : IsSelfAdjoint (field k f) := by
  have he : lowerOp k f = star (raiseOp k f) := rfl
  rw [field,he]
  exact show star _ = _ from by rw [star_add,star_star,add_comm]

theorem field_continuous (k : ℕ) : Continuous (fun f : E => field k f) :=
  (raiseOp k).continuous.add (ContinuousLinearMap.adjoint.continuous.comp (raiseOp k).continuous)


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
