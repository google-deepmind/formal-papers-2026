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

public import Papers.quantum_learning_and_measurement.LearnBridgeLabPrice

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A known spectral line with unknown power (S39)

For one fixed location, the full laboratory distance between two
Gaussian line models is bounded by a constant times their difference
in power. The bound is uniform in the location.
-/

noncomputable section
namespace QuantumLearning.Stationary.Lines.Known

open MeasureTheory Finset Bands Spectrum Wick Wick.Readout

variable {ι : Type} [Fintype ι] {M s G a b : ℝ} {m : ℤ}

private def shape (m n : ℤ) := (weight n (freq m) + weight n (-freq m))/2

private theorem shape_pos (m n : ℤ) : 0 ≤ shape m n :=
  div_nonneg (add_nonneg (weight_pos _ _) (weight_pos _ _)) zero_le_two

private theorem shape_sum (m : ℤ) (S : Finset ℤ) : ∑ n ∈ S, shape m n ≤ 2 := by
  have h (w : ℝ) : ∑ n ∈ S, weight n w ≤ 2 := by
    have hsum : HasSum (fun n => weight n w) 2 := taper_sum w
    exact (hsum.summable.sum_le_tsum S (fun i _ => weight_pos i w)).trans_eq hsum.tsum_eq
  simp only [shape,← Finset.sum_div,Finset.sum_add_distrib]
  linarith only [h (freq m), h (-freq m)]

private theorem mode_eq (i : ι) (ha : admissible M s (m, a)) (n : ℤ) :
    (spike i ha).mode i i n = ((a*shape m n : ℝ) : ℂ) := by
  simp only [mode, spike_entry,mul_one]
  change (∫ w, (weight n w : ℂ) ∂paired m a) = _
  rw [pair_integral m ha.1]
  simp only [Complex.real_smul,shape]
  push_cast
  ring

/-- A bound on the sum of the absolute Fourier coefficient errors. -/
theorem line_close (i : ι) (ha : admissible M s (m, a)) (hb : admissible M s (m, b)) :
    (spike i ha).Close (spike i hb) 1 (2*|a-b|) := by
  classical
  intro j k S
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp only [mode_eq,← Complex.ofReal_sub,← sub_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg (shape_pos m _),pow_one,← Finset.mul_sum]
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (shape_sum m S) (abs_nonneg _)
    simp [mode,entry,spike,hk]
  simp [mode,entry,spike,hj]

/-- This controls the supremum of half trace distances, including all
finite feedback and reference systems. -/
theorem line_distance (i : ι) (ha : admissible M s (m, a)) (hb : admissible M s (m, b)) :
    Lab.distance G id (spike i ha) (spike i hb) ≤ Receiver.scale 1 M G * (2*|a-b|) := by
  rw [Lab.distance_exact]
  exact During.operational_four (D := id) G (line_close i ha hb) le_rfl (by positivity)


end QuantumLearning.Stationary.Lines.Known
end

end Papers.quantum_learning_and_measurement
