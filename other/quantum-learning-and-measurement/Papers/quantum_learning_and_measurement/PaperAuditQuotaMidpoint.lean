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

public import Papers.quantum_learning_and_measurement.GateTetraChance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The variance of the midpoint ranks of a discrete distribution
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Quota

open Finset

/-- Midpoint of the interval of mass occupied by an error count. -/
def mark (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range i, p j) + p i / 2 - 1 / 2

variable {N : ℕ} {p : ℕ → ℝ}

theorem mark_mean (hp : ∑ i ∈ range N, p i = 1) :
    (∑ i ∈ range N, p i * mark p i) = 0 := by
  let F (j : ℕ) := ((∑ i ∈ range j, p i) - 1/2)^2 / 2
  have h (i : ℕ) : p i * mark p i = F (i + 1) - F i := by
    simp only [mark, F, sum_range_succ]
    ring
  simp_rw [h]
  rw [sum_range_sub]
  norm_num [F, hp]

theorem mark_identity (hp : ∑ i ∈ range N, p i = 1) :
    (∑ i ∈ range N, (12 * p i * mark p i ^ 2 + p i ^ 3)) = 1 := by
  let F (j : ℕ) := 4 * ((∑ i ∈ range j, p i) - 1/2)^3
  have h (i : ℕ) : 12 * p i * mark p i ^ 2 + p i ^ 3 = F (i + 1) - F i := by
    simp only [mark, F, sum_range_succ]
    ring
  simp_rw [h]
  rw [sum_range_sub]
  norm_num [F, hp]

theorem spread (hp : ∑ i ∈ range N, p i = 1) (f : ℕ → ℝ) :
    (∑ i ∈ range N, ∑ j ∈ range N, p i * (p j * (f i - f j)^2)) =
      2 * ((∑ i ∈ range N, p i * f i ^ 2) - (∑ i ∈ range N, p i * f i) ^ 2) := by
  have h (i j : ℕ) : p i * (p j * (f i - f j)^2) =
      p i * f i ^ 2 * p j - 2 * (p i * f i) * (p j * f j) + p i * (p j * f j ^ 2) := by
    ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, mul_one,
    ← sum_mul, one_mul]
  ring

end QuantumLearning.PaperAudit.Quota
end

end Papers.quantum_learning_and_measurement
