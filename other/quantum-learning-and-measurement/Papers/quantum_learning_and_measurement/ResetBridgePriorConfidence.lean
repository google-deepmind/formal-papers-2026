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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorVotes

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable {k : ℕ} {p₀ : Ω → ℝ} {γ : ℝ}
open Finset

/-- `minority` is given by `univ.filter (fun w => 2 * (votes S w).card ≤ k)`. -/
def minority (S : Finset Ω) (k : ℕ) : Finset (Fin k → Ω) :=
  univ.filter (fun w => 2 * (votes S w).card ≤ k)

theorem minority_estimate (hp : ∀ y, 0 ≤ p₀ y) (ht : ∑ y, p₀ y = 1)
    (S : Finset Ω) (hs : 1 / 2 + γ ≤ ∑ y ∈ S, p₀ y) (hγ : 0 < γ) (hk : 0 < k) :
    (∑ w ∈ minority S k, weight p₀ w) ≤ 1 / (k * γ^2) := by
  let f := centre S (∑ y ∈ S, p₀ y)
  have he := variance ht (centre_zero ht S) k
  have hl : (∑ w ∈ minority S k, weight p₀ w) * (k*γ)^2 ≤ k := by
    rw [sum_mul]
    calc
      _ ≤ ∑ w ∈ minority S k, weight p₀ w * total f w ^ 2 :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (minority_loss S _ hs hγ w (mem_filter.mp hw).2) (weight_pos hp _)
      _ ≤ ∑ w : Fin k → Ω, weight p₀ w * total f w ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
          mul_nonneg (weight_pos hp _) (sq_nonneg _)
      _ ≤ k := he.le.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (centre_sq hp ht S))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  linarith only [hl]

/-- `copies` is given by `⌈1024 / γ^2⌉₊`. -/
def copies (γ : ℝ) := ⌈1024 / γ^2⌉₊

theorem copies_pos (hγ : 0 < γ) : 0 < copies γ := by
  unfold copies
  positivity

theorem minority_bound (hp : ∀ y, 0 ≤ p₀ y) (ht : ∑ y, p₀ y = 1)
    (S : Finset Ω) (hs : 1 / 2 + γ ≤ ∑ y ∈ S, p₀ y) (hγ : 0 < γ) :
    (∑ w ∈ minority S (copies γ), weight p₀ w) ≤ 1 / 1024 := by
  apply (minority_estimate hp ht S hs hγ (copies_pos hγ)).trans
  apply one_div_le_one_div_of_le (by norm_num)
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
