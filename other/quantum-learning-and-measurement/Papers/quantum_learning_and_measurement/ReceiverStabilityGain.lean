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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityCalibrate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform precision comparison for every error satisfying the scalar test
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

theorem comparison {δ c : ℝ} (hd : 0 ≤ δ) (hl : 0 < kept δ) (hc : 0 ≤ c)
    (hu : c * (penalty * oneRate δ) ^ 2 < (kept δ) ^ 2)
    (w : Fit) (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten) :
    c * oneLimit δ gs.flatten ^ 2 * noise w gs < total w gs ^ 2 := by
  have hq := selected_pos w
  have hr := reference_pos
  calc
    _ = c * (oneRate δ * reference)^2 * (noise w gs * ratio gs.flatten ^ 2) := by
      unfold oneLimit
      ring
    _ ≤ c * (oneRate δ * reference)^2 * (planValue w selected * penalty^2) :=
      mul_le_mul_of_nonneg_left (five_noise w hg h) (by positivity)
    _ = (c * (penalty*oneRate δ)^2) * (planValue w selected * reference^2) := by ring
    _ < (kept δ)^2 * (planValue w selected * reference^2) :=
      mul_lt_mul_of_pos_right hu (by positivity)
    _ = (Real.sqrt (planValue w selected) * (kept δ*reference))^2 := by
      rw [mul_pow,Real.sq_sqrt hq.le]
      ring
    _ ≤ total w gs ^ 2 := pow_le_pow_left₀ (by positivity) (signal_lower hd w hg h) 2

theorem improvement {δ c : ℝ} (hd : 0 ≤ δ) (hl : 0 < kept δ) (hc : 0 ≤ c)
    (hu : c * (penalty * oneRate δ) ^ 2 < (kept δ) ^ 2) (w q : Fit)
    (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten)
    (hn : old gs.flatten = template) :
    c * best (Survey arbitrary q [gs.flatten]) singleTiming.fit <
      1 / (noise w gs / total w gs ^ 2) := by
  have hp := noise_pos w hg h
  have ht := total_pos hd hl w hg h
  have hb := comparison hd hl hc hu w hg h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (final_best q h hn) hc)
  rw [div_div_eq_mul_div,one_mul,lt_div_iff₀ hp]
  exact hb

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
