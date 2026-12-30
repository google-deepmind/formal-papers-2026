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

public import Papers.quantum_learning_and_measurement.LearnBridgeCoefficient
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exponential majorants and uniform factorial tails
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

variable {R d : ℝ}

/-- `majorant` is given by `B * (R^n / (n.factorial : ℝ))`. -/
def majorant (B R : ℝ) (n : ℕ) := B * (R^n / (n.factorial : ℝ))

theorem majorant_sum (B R : ℝ) : HasSum (majorant B R) (B * Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp R).mul_left B

theorem majorant_nonneg (hB : 0 ≤ B) (hR : 0 ≤ R) (n : ℕ) : 0 ≤ majorant B R n := by
  unfold majorant
  positivity

theorem scale_majorant (hB : 0 ≤ B) (hR : 0 ≤ R) (hd : 1 ≤ d)
    (hk : k ≤ n) : majorant B R n * d^k ≤ majorant B (d*R) n := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hk)
    (majorant_nonneg hB hR n)).trans_eq ?_
  rw [majorant, majorant, mul_pow]
  ring

theorem coefficient_tail (hB : 0 ≤ B) (hR : 0 ≤ R) (hd : 1 ≤ d)
    (hk : k ≤ n) : majorant B R n ≤ B * Real.exp (d*R) / d^k := by
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < d) _)).mpr
  refine (scale_majorant hB hR hd hk).trans ?_
  have h := majorant_sum B (d*R)
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n (fun j _ => majorant_nonneg hB
    (mul_nonneg (by linarith) hR) j)

theorem factorial_tail (hB : 0 ≤ B) (hR : 0 ≤ R) (hd : 1 ≤ d) (k : ℕ) :
    (∑' j : ℕ, majorant B R (j+k)) ≤ B * Real.exp (d*R) / d^k := by
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < d) _)).mpr
  rw [← tsum_mul_right]
  have h := majorant_sum B (d*R)
  rw [← h.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj (fun j => j+k) (by intro i j e; exact Nat.add_right_cancel e)
    (fun j _ => majorant_nonneg hB (mul_nonneg (by linarith) hR) j)
    (fun j => scale_majorant hB hR hd (by omega : k ≤ j+k))
    (((summable_nat_add_iff k).mpr (majorant_sum B R).summable).mul_right (d^k))
    h.summable

theorem norm_tail (hB : 0 ≤ B) (hR : 0 ≤ R) (hd : 1 ≤ d)
    (hp : ∀ n, ‖p n‖ ≤ majorant B R n) (k : ℕ) :
    ‖∑' j : ℕ, p (j+k)‖ ≤ B * Real.exp (d*R) / d^k := by
  have hS := (summable_nat_add_iff k).mpr (majorant_sum B R).summable
  have hs := hS.of_norm_bounded (f := fun j => p (j+k)) (fun _ => hp _)
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  exact (hs.norm.tsum_le_tsum (fun _ => hp _) hS).trans (factorial_tail hB hR hd k)


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
