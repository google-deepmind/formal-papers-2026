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

public import Papers.quantum_learning_and_measurement.RetryTails

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # Rational upper bounds by repeated squaring and fifth powers
Each displayed decimal is rounded upwards. No floating-point arithmetic
enters the proofs. -/

noncomputable section
namespace QuantumLearning.GateTetra.Retry
open Matrix
open scoped ComplexConjugate

private lemma pow_step {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x ^ n ≤ b)
    (k : ℕ) (c : ℝ) (hc : b ^ k ≤ c) : x^(n*k) ≤ c := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) h k).trans hc

lemma error242 :
    (tilt (608/10000000) (164/100))^10000 ≤ (164/(100:ℝ))^1 * (9/10) := by
  let t := tilt (608/10000000) (164/100)
  have ht : 0 ≤ t := by norm_num [t,tilt]
  have h2 : t^2 ≤ 1.000077825515 := by norm_num [t,tilt]
  have h4 := pow_step ht h2 2 1.000155657087 (by norm_num)
  have h8 := pow_step ht h4 2 1.000311338404 (by norm_num)
  have h16 := pow_step ht h8 2 1.00062277374 (by norm_num)
  have h80 := pow_step ht h16 5 1.003117749588 (by norm_num)
  have h400 := pow_step ht h80 5 1.015686255095 (by norm_num)
  have h2000 := pow_step ht h400 5 1.080930762518 (by norm_num)
  exact pow_step ht h2000 5 _ (by norm_num)

lemma extra242 :
    (tilt (95/10000) (105/100))^10000 ≤ (105/(100:ℝ))^100 * (878/1000) := by
  let t := tilt (95/10000) (105/100)
  have ht : 0 ≤ t := by norm_num [t,tilt]
  have h2 : t^2 ≤ 1.000950225625 := by norm_num [t,tilt]
  have h4 := pow_step ht h2 2 1.001901354179 (by norm_num)
  have h8 := pow_step ht h4 2 1.003806323506 (by norm_num)
  have h16 := pow_step ht h8 2 1.007627135111 (by norm_num)
  have h80 := pow_step ht h16 5 1.03872186135 (by norm_num)
  have h400 := pow_step ht h80 5 1.209195048838 (by norm_num)
  have h2000 := pow_step ht h400 5 2.585126509715 (by norm_num)
  exact pow_step ht h2000 5 _ (by norm_num)

lemma error186 :
    (tilt (97/1000000) (103/100))^10000 ≤ (103/(100:ℝ))^1 * (9996/10000) := by
  let t := tilt (97/1000000) (103/100)
  have ht : 0 ≤ t := by norm_num [t,tilt]
  have h2 : t^2 ≤ 1.000005820009 := by norm_num [t,tilt]
  have h4 := pow_step ht h2 2 1.000011640052 (by norm_num)
  have h8 := pow_step ht h4 2 1.00002328024 (by norm_num)
  have h16 := pow_step ht h8 2 1.000046561022 (by norm_num)
  have h80 := pow_step ht h16 5 1.000232826791 (by norm_num)
  have h400 := pow_step ht h80 5 1.001164676165 (by norm_num)
  have h2000 := pow_step ht h400 5 1.005836961339 (by norm_num)
  exact pow_step ht h2000 5 _ (by norm_num)

lemma extra186 :
    (tilt (57/10000) (105/100))^10000 ≤ (105/(100:ℝ))^60 * (93/100) := by
  let t := tilt (57/10000) (105/100)
  have ht : 0 ≤ t := by norm_num [t,tilt]
  have h2 : t^2 ≤ 1.000570081225 := by norm_num [t,tilt]
  have h4 := pow_step ht h2 2 1.001140487443 (by norm_num)
  have h8 := pow_step ht h4 2 1.002282275598 (by norm_num)
  have h16 := pow_step ht h8 2 1.004569759978 (by norm_num)
  have h80 := pow_step ht h16 5 1.023058583425 (by norm_num)
  have h400 := pow_step ht h80 5 1.120733921944 (by norm_num)
  have h2000 := pow_step ht h400 5 1.768123457623 (by norm_num)
  exact pow_step ht h2000 5 _ (by norm_num)

lemma two_numbers :
    (9/10:ℝ)^100 / (164/100) + (878/1000:ℝ)^100 / (105/100) < 1/50000 := by
  norm_num

end QuantumLearning.GateTetra.Retry

end

end Papers.quantum_learning_and_measurement
