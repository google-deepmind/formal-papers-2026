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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityConstants

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A lower bound on the signal surviving the change of waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {law : Rule} {q : Fit} {ps : List Sample} {gs : List (List Sample)} {ε : ℝ}
variable {f g : Direction → ℝ → ℝ} {s t : ℝ}

/-- `total` is given by `planValue w selected + offset w gs`. -/
def total (w : Fit) (gs : List (List Sample)) :=
  planValue w selected + offset w gs

theorem root_floor (w : Fit) : low*reference ≤ Real.sqrt (planValue w selected) :=
  (Real.le_sqrt (mul_nonneg (by norm_num [low]) reference_pos.le)
    (selected_pos _).le).mpr (five_lower w)

theorem offset_bound {δ : ℝ} (hδ : 0 ≤ δ) (w : Fit)
    (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten) :
    |offset w gs| ≤ Real.sqrt (planValue w selected) * (errorRate*δ*reference) := by
  have ho := cumulative w h
  rw [hg,selected_sizes hg] at ho
  have hp := reference_pos
  have he := errorRate_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (selected_pos w).le]
  refine ho.trans (mul_le_mul_of_nonneg_left ?_ (selected_pos w).le)
  refine (mul_le_mul_of_nonneg_right budget_five.le (sq_nonneg _)).trans_eq ?_
  unfold allowance
  ring

theorem signal_lower {δ : ℝ} (hδ : 0 ≤ δ) (w : Fit)
    (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten) :
    Real.sqrt (planValue w selected) * (kept δ*reference) ≤ total w gs := by
  have hp := (abs_le.mp (offset_bound hδ w hg h)).1
  have ht := mul_le_mul_of_nonneg_left (root_floor w) (Real.sqrt_nonneg (planValue w selected))
  rw [← sq,Real.sq_sqrt (selected_pos _).le] at ht
  rw [kept,total]
  linarith only [hp,ht]

theorem total_pos {δ : ℝ} (hδ : 0 ≤ δ) (hl : 0 < kept δ) (w : Fit)
    (hg : grouped gs = selected) (h : permitted (allowance δ) gs.flatten) :
    0 < total w gs :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (selected_pos _)) (mul_pos hl reference_pos))
    (signal_lower hδ w hg h)

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
