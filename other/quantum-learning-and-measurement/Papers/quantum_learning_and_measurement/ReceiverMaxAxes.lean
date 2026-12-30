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

public import Papers.quantum_learning_and_measurement.ReceiverSmooth
public import Papers.quantum_learning_and_measurement.ReceiverAxisUnique

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality conditions for a full protected block
-/

noncomputable section
namespace QuantumLearning.Receiver

open GuardedPhase


variable {w : Fit} {b : Step → ℝ} {z : Step → Orientation}

theorem optimal_orientations (hw : Window protectedFit.center protectedRadius w)
    (hb : b ∈ cube Step)
    (he : response (measured z (probe w)) (lossRatios exposureLoss) b = fullSlope w) :
    b = choiceAt w ∧ ∀ i, z i = directions w (exposures i) := by
  have hs (i : Step) : measured z (probe w) i ≤ demand w i :=
    (le_abs_self _).trans (panel_sup (z i) w (exposures i))
  have ha : signal (measured z (probe w)) b ≤ signal (demand w) b :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hs i) (hb i).1)
  have hp := normalizer_pos ratios_pos b
  have hm : Maximizes w b := by
    exact ⟨hb,le_antisymm (response_le_full w hb)
      (he.symm.trans_le (div_le_div_of_nonneg_right ha hp.le))⟩
  refine ⟨hm.unique (choice_spec w) hw,fun i => ?_⟩
  apply Orientation.unique_along _ (guard_nonzero hw i)
  change measured z (probe w) i = demand w i
  apply le_antisymm (hs i)
  by_contra! hn
  have hl : signal (measured z (probe w)) b < signal (demand w) b :=
    Finset.sum_lt_sum (s := Finset.univ) (f := fun j => measured z (probe w) j * b j)
      (g := fun j => demand w j * b j) (fun j _ => mul_le_mul_of_nonneg_right (hs j) (hb j).1)
      ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_right hn ((hm.stationary hw) i).1⟩
  have hf : response (measured z (probe w)) (lossRatios exposureLoss) b <
      response (demand w) (lossRatios exposureLoss) b :=
    div_lt_div_of_pos_right hl hp
  exact hf.ne (he.trans hm.2.symm)

theorem optimal_axes_sign (hw : Window protectedFit.center protectedRadius w)
    (hb : b ∈ cube Step)
    (he : |response (measured z (probe w)) (lossRatios exposureLoss) b| = fullSlope w) :
    b = choiceAt w ∧ ((∀ i, z i = directions w (exposures i)) ∨
      ∀ i, (z i).reverse = directions w (exposures i)) := by
  rcases le_total 0 (response (measured z (probe w)) (lossRatios exposureLoss) b) with h|h
  · rw [abs_of_nonneg h] at he
    have hu := optimal_orientations hw hb he
    exact ⟨hu.1,.inl hu.2⟩
  · rw [abs_of_nonpos h] at he
    have hr : response (measured (fun i => (z i).reverse) (probe w)) (lossRatios exposureLoss) b =
        -response (measured z (probe w)) (lossRatios exposureLoss) b := by
      simp only [response,signal,measured,Orientation.reverse_rate,neg_mul,
        Finset.sum_neg_distrib,neg_div]
    have hu := optimal_orientations hw hb (hr.trans he)
    exact ⟨hu.1,.inr hu.2⟩

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
