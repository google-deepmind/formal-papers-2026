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

public import Papers.quantum_learning_and_measurement.CertFiniteRounds

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Explicit exponent of a whole number of complete blocks
-/

noncomputable section
namespace Phase.Certification.Finite

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator Kronecker

open Integrated.Cuts
open Real
variable {d S ε η : ℝ} {k n L t : ℕ}

/-- `bellPrice` is given by `n * (ε^2/d)`. -/
def bellPrice (d ε n : ℝ) := n * (ε^2/d)
/-- `coherentPrice` is given by `((n/t:ℕ):ℝ) * blockGain d k t ε`. -/
def coherentPrice (d ε : ℝ) (n k t : ℕ) :=
  ((n/t:ℕ):ℝ) * blockGain d k t ε

theorem small_time (hd : 0 < d) (he : 0 < ε)
    (h : (t : ℝ) * k * ε / d ≤ 2) :
    blockGain d k t ε = (((t:ℝ)*k*ε/(18*d))^2) / (2704*k) := by
  have hl : (t:ℝ)*k*ε/(18*d) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    rw [div_le_iff₀ hd] at h
    linarith only [hd,h]
  exact congrArg (· / (2704*(k:ℝ)))
    (min_eq_right (pow_le_one₀ (by positivity) hl (n := 2)))

theorem price_floor (hd : 0 < d) (he : 0 < ε) (hk : 0 < k)
    (ht : 0 < t) (hn : t ≤ n) (h : (t : ℝ) * k * ε / d ≤ 2) :
    bellPrice d ε n * ((t:ℝ)*k / d) ≤ 1752192 * coherentPrice d ε n k t := by
  rw [coherentPrice,small_time hd he h,bellPrice]
  have hp : 0 < (k:ℝ) := by positivity
  have hg := mul_le_mul_of_nonneg_right (rounds_size ht hn)
    (show 0 ≤ (ε^2/d) * ((t:ℝ)*k/d) by positivity)
  rw [mul_assoc]
  refine hg.trans_eq ?_
  field_simp
  ring

theorem split_score (hd : 0 < d) (he : 0 < ε) :
    Resources.score d S ε n ≤ bellPrice d ε n * (1 + min S (d/ε) / d) := by
  rcases le_total S (d/ε) with h|h
  · rw [min_eq_left h,Resources.score,bellPrice,← mul_div_assoc]
    exact min_le_right _ _
  · rw [min_eq_right h,Resources.score,bellPrice]
    refine (min_le_left _ _).trans ?_
    field_simp
    nlinarith [show 0 ≤ (n:ℝ)*ε by positivity]

end Phase.Certification.Finite


end

end Papers.quantum_learning_and_measurement
