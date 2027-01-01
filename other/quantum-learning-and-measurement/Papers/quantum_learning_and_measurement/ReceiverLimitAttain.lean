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

public import Papers.quantum_learning_and_measurement.ReceiverLimitFinal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact lower bound for the best single reading on the proposed waveform
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- `benchmark` is given by `(N:ℝ) / (axisScale * highScale) + δ/1200 * (m:ℝ) / axisScale^2`. -/
def benchmark (N : ℕ) (m : ℤ) (δ : ℝ) :=
  (N:ℝ) / (axisScale * highScale) + δ/1200 * (m:ℝ) / axisScale^2

/-- `singleBound` is given by `(991/1000:ℝ)^200 * benchmark N m δ`. -/
def singleBound (N : ℕ) (m : ℤ) (δ : ℝ) :=
  (991/1000:ℝ)^200 * benchmark N m δ

variable {δ : ℝ} {w : Fit} {p : Pulse} {t : Tick}
variable {ps : List Pulse} {xs : List (List Pulse)} {r : Row} {rs : List Row}

theorem benchmark_low (N : ℕ) (m : ℤ) (δ : ℝ) :
    benchmark N m δ * reference ≤
      (N:ℝ)/axisScale + allowance δ * (m:ℝ) / axisScale^2 := by
  have hp := axisScale_pos
  have ht := reference_pos.trans_le scale_bounds.2
  have he : (N:ℝ) / (axisScale * highScale) * reference ≤ (N:ℝ)/axisScale := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right scale_bounds.2
      (mul_nonneg (Nat.cast_nonneg N) hp.le)]
  rw [benchmark,add_mul,allowance]
  exact add_le_add he (le_of_eq (by ring))

theorem attainable {N : ℕ} {m : ℤ} (hd : 0 ≤ δ) (hs : 0 < singleBound N m δ)
    (hl : ps.length = 200) (he : ps.all Pulse.small = true) (hm : sumMass ps = m)
    (hn : centered (ps.map Pulse.entry) N = true) :
    (singleBound N m δ * reference)^2 ≤
      best (Survey arbitrary (0,0) [field δ ps]) singleTiming.fit := by
  let a := (N:ℝ)/axisScale + allowance δ * (m:ℝ) / axisScale^2
  have hv : singleBound N m δ * reference ≤ transmission (field δ ps)*a := by
    rw [transmission_all,hl,singleBound,mul_assoc]
    exact mul_le_mul_of_nonneg_left (benchmark_low _ _ _) (by positivity)
  have hp := mul_pos hs reference_pos
  have hz : field δ ps ≠ [] := List.ne_nil_of_length_pos (by simp [field,hl])
  refine (pow_le_pow_left₀ hp.le hv 2).trans
    (readout_le_best hz (trial_program δ he) (legal_wave hd he) ?_ (hp.trans_le hv))
  intro d
  rw [trial,centered_rate hn,hm]
  unfold a
  ring

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
