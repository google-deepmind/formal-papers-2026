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

public import Papers.quantum_learning_and_measurement.ReceiverRealize
public import Papers.quantum_learning_and_measurement.ReceiverWindow

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Full protected support as a function of both background coordinates
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase


/-- `demand` is given by `panelSpeed w (exposures i)`. -/
def demand (w : Fit) (i : Step) := panelSpeed w (exposures i)
/-- `fullSlope` is given by `coherentValue (demand w) (lossRatios exposureLoss)`. -/
def fullSlope (w : Fit) := coherentValue (demand w) (lossRatios exposureLoss)
/-- `fullPrice` is given by `fullSlope w ^ 2`. -/
def fullPrice (w : Fit) := fullSlope w ^ 2

theorem demand_nonneg (w : Fit) (i : Step) : 0 ≤ demand w i :=
  (abs_nonneg _).trans (panel_sup (directions w (exposures i)) w (exposures i))

theorem response_le_full (w : Fit) {b : Step → ℝ} (hb : b ∈ cube Step) :
    response (demand w) (lossRatios exposureLoss) b ≤ fullSlope w :=
  (coherent_greatest ratios_pos _).2 ⟨b,hb,rfl⟩

theorem fullSlope_nonneg (w : Fit) : 0 ≤ fullSlope w := by
  let b := fun _ : Step => (0:ℝ)
  have hb : b ∈ cube Step := fun _ => ⟨le_rfl,zero_le_one⟩
  exact le_trans (div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (demand_nonneg w i) (hb i).1) (normalizer_pos ratios_pos b).le) (response_le_full w
        hb)

theorem full_best (w : Fit) :
    ∃ b ∈ cube Step, response (demand w) (lossRatios exposureLoss) b = fullSlope w :=
  (coherent_greatest ratios_pos _).1

theorem bound_signals {x b : Step → ℝ} (w : Fit) (hb : b ∈ cube Step)
    (hx : ∀ i, |x i| ≤ demand w i) :
    |response x (lossRatios exposureLoss) b| ≤ fullSlope w := by
  have hp := normalizer_pos ratios_pos b
  apply le_trans _ (response_le_full w hb)
  rw [response,abs_div,abs_of_pos hp,response]
  apply div_le_div_of_nonneg_right _ hp.le
  unfold signal
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (hb i).1]
  exact mul_le_mul_of_nonneg_right (hx i) (hb i).1

theorem full_square {A : Step → Entry} {H : ℕ} (w : Fit) (hh : 0 < H)
    (he : (List.ofFn A).map Entry.input = template) (hv : ∀ i, (A i).suitable H) :
    (whole (List.ofFn A) (probe w) / H)^2 /
      ((totalCost H (List.ofFn A) : ℝ) / (scaledCost H : ℝ)^200) ≤ fullPrice w := by
  obtain ⟨z,hz⟩ := reads_eq hv
  have hb : levels H A ∈ cube Step := fun i => Entry.level_valid (hv i) hh
  have hu := bound_signals (x := measured z (probe w)) w hb
    (fun i => panel_sup _ _ _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,response,← inputs_agree he,div_pow,hz,product_cost A hh] at hs
  exact hs

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
