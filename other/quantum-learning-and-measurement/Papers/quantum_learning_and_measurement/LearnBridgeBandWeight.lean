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

public import Papers.quantum_learning_and_measurement.LearnBridgeFrequencyBands

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Dyadic group bounds for the taper at a single incident frequency
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Bands

variable {j J K : ℕ} {σ B A L ε δ C : ℝ} {S : Finset ℤ}
  {P Q : Spectrum ι M}

open Spectrum

/-- `order` is given by `min s 1`. -/
def order (s : ℝ) := min s 1

theorem order_pos (hs : 0 < s) : 0 < order s := lt_min hs zero_lt_one

theorem order_le (s : ℝ) : order s ≤ 1 := min_le_right _ _

theorem order_base (s : ℝ) : order s ≤ s := min_le_left _ _

theorem shell_negative : -n ∈ shell j ↔ n ∈ shell j := by
  simp [shell_iff]

theorem shell_reflect (j : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ shell j, f (-n) = ∑ n ∈ shell j, f n := by
  refine sum_bij (fun n _ => -n) (fun _ hn => shell_negative.mpr hn)
    (fun _ _ _ _ h => neg_injective h) ?_ (fun _ _ => rfl)
  exact fun n hn => ⟨-n,shell_negative.mpr hn,neg_neg _⟩

theorem low_weight (hj : j ≠ 0) (hn : n ∈ shell j) (hw : |w| ≤ size j) :
    weight n w ≤ 4 / (size j)^2 := by
  have hx : size j ≤ |w-Real.pi*n| := by
    have h := norm_sub_norm_le (Real.pi*n) w
    rw [norm_sub_rev,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_mul,abs_of_pos Real.pi_pos] at h
    linarith [shell_frequency hj hn,
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg (n:ℝ)),size_pos j]
  exact (taper_tail (abs_pos.mp ((size_pos j).trans_le hx))).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (size_pos j))
      ((pow_le_pow_left₀ (size_pos j).le hx 2).trans_eq (sq_abs _)))

theorem low_sum (hj : j ≠ 0) (hw : |w| ≤ size j) :
    ∑ n ∈ shell j, weight n w ≤ 16 / size j := by
  refine (sum_le_sum fun _ hn => low_weight hj hn hw).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hp := size_pos j
  refine (mul_le_mul_of_nonneg_right (shell_card j) (by positivity :
    (0:ℝ) ≤ 4/(size j)^2)).trans_eq ?_
  field_simp
  ring

theorem high_sum (j : ℕ) (w : ℝ) : ∑ n ∈ shell j, weight n w ≤ 2 := by
  have ht : HasSum (fun n => weight n w) 2 := taper_sum w
  exact (ht.summable.sum_le_tsum _ (fun n _ => weight_pos n w)).trans_eq ht.tsum_eq

/-- `profile` is given by `1+|w|^s`. -/
def profile (s w : ℝ) := 1+|w|^s

theorem profile_one (s w : ℝ) : 1 ≤ profile s w :=
  le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

theorem shell_weight (hs : 0 < s) (j : ℕ) (w : ℝ) :
    ∑ n ∈ shell j, weight n w ≤ (16 / (size j)^(order s)) * profile s w := by
  have hp := size_pos j
  have h₁ := profile_one s w
  by_cases hj : j = 0
  · rw [hj,size_zero,Real.one_rpow]
    exact (high_sum 0 w).trans (by linarith)
  rcases le_total |w| (size j) with hw | hw
  · refine (low_sum hj hw).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁))
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact (Real.rpow_le_rpow_of_exponent_le (size_one j) (order_le s)).trans_eq
      (Real.rpow_one _)
  have hh : (size j)^(order s) ≤ profile s w :=
    (Real.rpow_le_rpow_of_exponent_le (size_one j) (order_base s)).trans
      ((Real.rpow_le_rpow hp.le hw hs.le).trans (le_add_of_nonneg_left zero_le_one))
  exact (high_sum j w).trans (by
    rw [← mul_div_right_comm,le_div_iff₀ (by positivity)]
    linarith)


end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
