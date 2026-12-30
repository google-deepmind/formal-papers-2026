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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeriesTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coefficient extraction from all real settings of a bounded analytic signal
-/

open Finset Metric
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control

variable {a b z : ℂ} {k n : ℕ} {B : ℝ} {p : ℕ → ℂ}

variable {R δ : ℝ}

/-- `Signal` is given by `(∀ j, ‖p j‖ ≤ majorant 2 R j) ∧ ∀ x : ℝ, |x| ≤ 1 → ‖∑' j, p j * (x :
ℂ)^j‖ ≤ 2*δ`. -/
def Signal (p : ℕ → ℂ) (R δ : ℝ) :=
  (∀ j, ‖p j‖ ≤ majorant 2 R j) ∧
  ∀ x : ℝ, |x| ≤ 1 → ‖∑' j, p j * (x : ℂ)^j‖ ≤ 2*δ

theorem scaled_coefficients {x : ℝ} (hx : |x| ≤ 1) (hp : ∀ j, ‖p j‖ ≤ majorant B R j)
    (j : ℕ) : ‖p j * (x : ℂ)^j‖ ≤ majorant B R j := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans (hp j)

theorem truncate_signal (hR : 0 ≤ R) (hp : Signal p R δ)
    (hk : 2 * Real.exp (2 * R) / 2 ^ k ≤ δ) :
    ∀ x : ℝ, |x| ≤ 1 → ‖seriesPoly p k x‖ ≤ 3*δ := by
  intro x hx
  let q := fun j => p j * (x : ℂ)^j
  have hq : ∀ j, ‖q j‖ ≤ majorant 2 R j := scaled_coefficients hx hp.1
  have hs := (majorant_sum 2 R).summable.of_norm_bounded hq
  have he : seriesPoly p k x = (∑' j, q j) - (∑' j, q (j+(k+1))) :=
    eq_sub_of_add_eq (hs.sum_add_tsum_nat_add (k+1))
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have ht := norm_tail zero_le_two hR one_le_two hq (k+1)
  have hh : 2 * Real.exp (2*R) / 2^(k+1) ≤ δ :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ k))).trans hk
  exact (add_le_add (hp.2 x hx) (ht.trans hh)).trans_eq (by ring)

theorem extract (hR : 0 ≤ R) (hp : Signal p R δ) (hδ : 0 ≤ δ)
    (hk₁ : 0 < k) (hk : 2 * Real.exp (2 * R) / 2 ^ k ≤ δ) (n : ℕ) :
    ‖p n‖ ≤ 3 * δ * Real.exp 1 * (k : ℝ)^n := by
  rcases le_total n k with hn | hn
  · exact coefficient_bound hk₁ hn (truncate_signal hR hp hk)
  refine ((hp.1 _).trans ((coefficient_tail zero_le_two hR one_le_two hn).trans hk)).trans ?_
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hp' : 1 ≤ (k : ℝ)^n := one_le_pow₀ (by exact_mod_cast hk₁)
  calc
    δ ≤ 3 * δ := by linarith
    _ ≤ _ * Real.exp 1 := le_mul_of_one_le_right (by positivity) he
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hp'


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
