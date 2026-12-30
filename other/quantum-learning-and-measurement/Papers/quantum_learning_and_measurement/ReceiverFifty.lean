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

public import Papers.quantum_learning_and_measurement.ReceiverDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The largest integer full-strength weight occurs at fifty calls
-/

noncomputable section
namespace QuantumLearning.Receiver

/-- `decay` is given by `(k:ℝ) * (9801/10000:ℝ)^k`. -/
def decay (k : ℕ) : ℝ := (k:ℝ) * (9801/10000:ℝ)^k

theorem decay_up (k : ℕ) (hk : k < 50) : decay k ≤ decay (k+1) := by
  have he : (k:ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 by omega)
  rw [decay,decay,pow_succ,Nat.cast_add_one,mul_comm (k:ℝ),mul_comm _ ((9801/10000:ℝ)^k * _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem decay_down (k : ℕ) (hk : 50 ≤ k) : decay (k+1) ≤ decay k := by
  have he : 50 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [decay,decay,pow_succ,Nat.cast_add_one,mul_comm (k:ℝ),mul_comm _ ((9801/10000:ℝ)^k * _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem decay_max (k : ℕ) : decay k ≤ decay 50 := by
  rcases le_total k 50 with h|h
  · have hu (m : ℕ) : ∀ p : ℕ, p+m = 50 → decay p ≤ decay 50 := by
      induction m with
      | zero => exact fun _ h => le_of_eq (congrArg decay h)
      | succ m ih =>
        intro p hp
        exact (decay_up p (by omega)).trans (ih (p+1) (by omega))
    exact hu (50-k) k (by omega)
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (decay_down k hk).trans ih

theorem linear_cost (k : ℕ) :
    (k:ℝ) ≤ 92/5 * (1 + costRatio)^k := by
  have h : decay 50 ≤ 92/5 := by norm_num [decay]
  have he : (9801/10000:ℝ) = (1+costRatio)⁻¹ := by norm_num [costRatio]
  have hh := (decay_max k).trans h
  rw [decay, he, inv_pow, ← div_eq_mul_inv] at hh
  exact (div_le_iff₀ (pow_pos (add_pos zero_lt_one costRatio_pos) k)).mp hh

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
