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

public import Papers.quantum_learning_and_measurement.PulseEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Analytic check of the single-pulse entropy integral

This covers arbitrary pairs of finite laws. The logarithmic singularity
when a positive reference outcome vanishes at x = 0 is locally integrable.
-/

noncomputable section
namespace QuantumLearning.Pulse
open Real MeasureTheory

variable {ι : Type*} [Fintype ι] {p r : ι → ℝ}

lemma example_component (hp : IsLaw p) (hr : IsLaw r) (j : ι) :
    SymIntegral (fun x => p j * log (p j / law p r x j)) (p j - √(p j * r j)) := by
  rcases (hp.1 j).eq_or_lt with h | h
  · simpa [← h] using SymIntegral.zero
  let b := √(r j / p j)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : b ^ 2 = r j / p j := Real.sq_sqrt (div_nonneg (hr.1 j) h.le)
  have he : p j - √(p j * r j) = p j * (1 - b) := by
    have hk : √(p j * r j) = p j * b := by
      have hmul : p j * r j = (p j * b) ^ 2 := by rw [mul_pow, hsq]; field_simp
      rw [hmul, Real.sqrt_sq (mul_nonneg h.le hb)]
    rw [hk, mul_sub, mul_one]
  rw [he]
  refine (((symmetric_log_root 0 (by norm_num : (0 : ℝ) ≤ 1)).sub
    (symmetric_log_root 0 hb)).mul (p j)).congr ?_
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with x hx
  have h1 : x ^ 2 + b ^ 2 ≠ 0 := by positivity
  have h2 : p j / law p r x j = (x ^ 2 + 1 ^ 2) / (x ^ 2 + b ^ 2) := by
    rw [law, hsq]
    have := hr.1 j
    field_simp
    ring
  rw [h2, Real.log_div (by positivity) h1]
  simp only [logQuad, sub_zero]
  ring

theorem one_pulse_entropy (hp : IsLaw p) (hr : IsLaw r) :
    Integrable (fun x => relativeEntropy p (law p r x)) ∧
    (∫ x : ℝ, relativeEntropy p (law p r x)) = 2 * π * (1 - ∑ j, √(p j * r j)) := by
  have hs : ∀ᵐ x : ℝ, ∀ j, 0 < p j → 0 < law p r x j := by
    have hn : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx j hj
    unfold law
    have := hr.1 j
    positivity
  have h := entropy_integral hp (response_law hp hr) hs _ (example_component hp hr)
  rwa [Finset.sum_sub_distrib, hp.2] at h

theorem one_pulse_cost_eq_entropy (hp : IsLaw p) (hr : IsLaw r) :
    (∫ t : ℝ, ‖(drive 1 t : ℂ) • (axis p r).starProjection (amplitude p)‖ ^ 2) =
      (∫ x : ℝ, relativeEntropy p (law p r x)) / (2 * π) := by
  rw [response_cost hp hr, (one_pulse_entropy hp hr).2, mul_div_cancel_left₀ _ (by positivity)]

end QuantumLearning.Pulse


end

end Papers.quantum_learning_and_measurement
