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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledOutside

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A lower bound for the matched report against a refitted final readout
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- Fields of `Test` for A lower bound for the matched report against a refitted final readout:
`error`, `value`, `factor`, `common`, `budget`, `variance`. -/
structure Test (rs : List Row) (δ c γ : ℝ) (K : Row → ℝ) : Prop where
  /-- `Test.error` has type `0 ≤ δ`. -/
  error : 0 ≤ δ
  /-- `Test.value` has type `0 ≤ c`. -/
  value : 0 ≤ c
  /-- `Test.factor` has type `0 ≤ γ`. -/
  factor : 0 ≤ γ
  /-- `Test.common` has type `∀ r ∈ rs, Tag r δ c (K r)`. -/
  common : ∀ r ∈ rs, Tag r δ c (K r)
  /-- `Test.budget` has type `bills δ c K rs < low^2`. -/
  budget : bills δ c K rs < low^2
  /-- `Test.variance` has type `γ * (visibility 200)^2 * prices rs ≤ c^2`. -/
  variance : γ * (visibility 200)^2 * prices rs ≤ c^2

variable {δ a c k : ℝ} {w : Fit} {r : Row}
variable {ps : List Sample} {gs : List (List Sample)}
variable {rs : List Row} {K : Row → ℝ}

variable {γ : ℝ}

theorem Test.compare (h : Test rs δ c γ K)
    (hp : List.Forall₂ (Envelope w) rs (grouped gs))
    (he : permitted (allowance δ) gs.flatten) (hn : gs.flatten.length = 200) (q : Fit) :
    γ * best (Survey arbitrary q [gs.flatten]) singleTiming.fit * noise w gs <
      total w gs ^ 2 := by
  have hs := common_bound h.error h.value h.common h.budget hp he
  have hv := weighted_noise (ratio_pos he).le he hp (fun _ hg => missing hn he hg)
  have hf := free_nonneg w gs.flatten
  have hx := mul_nonneg (mul_nonneg h.value reference_pos.le) hf
  have hγ := h.factor
  have hu := mul_le_mul_of_nonneg_left (free_best w q he) hγ
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (noise_nonneg _ _))
  rw [transmit,hn]
  calc
    _ = γ * (visibility 200)^2 * (free w gs.flatten)^2 *
        (noise w gs * ratio gs.flatten ^ 2) := by ring
    _ ≤ γ * (visibility 200)^2 * (free w gs.flatten)^2 * (prices rs * reference^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (γ * (visibility 200)^2 * prices rs) * (reference*free w gs.flatten)^2 := by ring
    _ ≤ c^2 * (reference*free w gs.flatten)^2 :=
      mul_le_mul_of_nonneg_right h.variance (sq_nonneg _)
    _ = (c*reference*free w gs.flatten)^2 := by ring
    _ < total w gs ^ 2 := pow_lt_pow_left₀ hs hx (by decide)

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
