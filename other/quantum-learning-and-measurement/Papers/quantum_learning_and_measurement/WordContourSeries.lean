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

public import Papers.quantum_learning_and_measurement.WordContourDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The contour series and the mean recurrence

An independent computation of the mean from the coefficients. A geometric
majorant justifies evaluation on the closed disk and each index shift in
the three autocorrelation equations.
-/

noncomputable section
namespace QuantumLearning.WordContour

/-- `coeff` in the contour series and the mean recurrence. -/
def coeff : ℕ → ℝ
  | 0 => 3/5
  | 1 => -(13/40)*(3/5)
  | n+2 => -(13/40)*coeff (n+1) + 3/40*coeff n

theorem coeff_bound (n : ℕ) : |coeff n| ≤ (1/2)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [coeff]
  | one => norm_num [coeff]
  | more n h h' =>
    rw [coeff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 13/40),
      abs_of_pos (by norm_num : (0 : ℝ) < 3/40), pow_add, pow_succ] at *
    linarith only [h, h', show 0 ≤ (1/2 : ℝ)^n by positivity]

private theorem summable_half : Summable fun n : ℕ => (1/2 : ℝ)^n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem contour_series {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => (coeff n : ℂ)*z^(2*n+1)) (contour z) := by
  let u := fun n : ℕ => (coeff n : ℂ) * (z^2)^n
  have hu : Summable u := by
    apply Summable.of_norm_bounded summable_half
    intro n
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hz))).trans (coeff_bound n)
  have hu' : Summable (fun n => u (n+1)) := (summable_nat_add_iff 1).mpr hu
  have he : ∑' n, u (n+1+1) =
      (-(13/40)*z^2) * (∑' n, u (n+1)) + (3/40*z^4) * (∑' n, u n) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hu'.mul_left _).tsum_add (hu.mul_left _)]
    apply tsum_congr
    intro n
    dsimp only [u]
    rw [coeff.eq_3, pow_succ, pow_succ]
    push_cast
    ring
  have h0 : u 0 = 3/5 := by norm_num [u, coeff]
  have h1 : u 1 = -(13/40)*(3/5)*z^2 := by norm_num [u, coeff]
  have e0 := hu.tsum_eq_zero_add
  have e1 := hu'.tsum_eq_zero_add
  rw [h0] at e0
  rw [h1, he] at e1
  have h : (∑' n, u n) * z = contour z := by
    rw [contour, eq_div_iff (no_pole hz), den]
    linear_combination (40 + 13*z^2)*z*e0 + 40*z*e1
  rw [← h]
  have hh := hu.hasSum.mul_right z
  simpa only [u, pow_succ z (2*_), pow_mul, mul_assoc] using hh

/-- `corr` is given by `∑' n, coeff n * coeff (n+k)`. -/
def corr (k : ℕ) : ℝ := ∑' n, coeff n * coeff (n+k)

private theorem summable_pair (j k : ℕ) :
    Summable (fun n => coeff (n+j) * coeff (n+k)) := by
  apply Summable.of_norm_bounded summable_half
  intro n
  rw [Real.norm_eq_abs, abs_mul]
  have h := (coeff_bound (n+k)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact (mul_le_of_le_one_right (abs_nonneg _) h).trans ((coeff_bound (n+j)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n j)))

private theorem sum_recur (k : ℕ) :
    ∑' n, coeff (n+k) * coeff (n+2) =
      -(13/40) * (∑' n, coeff (n+k) * coeff (n+1)) +
        3/40 * (∑' n, coeff (n+k) * coeff n) := by
  have h := summable_pair k 0
  simp only [Nat.add_zero] at h
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_pair k 1).mul_left _).tsum_add (h.mul_left _)]
  apply tsum_congr
  intro n
  rw [coeff.eq_3]
  ring

/-- Equations for R₁, R₂, and R₀, respectively. -/
theorem mean_recurrence :
    corr 1 = -(13/40)*corr 0 + 3/40*corr 1 ∧
    corr 2 = -(13/40)*corr 1 + 3/40*corr 0 ∧
    corr 0 = 9/25 - 13/40*corr 1 + 3/40*corr 2 := by
  have h₀ := (summable_pair 0 0).tsum_eq_zero_add
  have h₁ := (summable_pair 0 1).tsum_eq_zero_add
  have h₂ := (summable_pair 1 1).tsum_eq_zero_add
  have hr := sum_recur 1
  have hs := sum_recur 2
  have hc : ∀ k, ∑' n, coeff (n+k) * coeff n = corr k :=
    fun k => tsum_congr fun _ => mul_comm _ _
  rw [hc] at hr
  rw [hc, show (∑' n, coeff (n+2)*coeff (n+1)) =
      ∑' n, coeff (n+1)*coeff (n+2) from tsum_congr fun _ => mul_comm _ _] at hs
  unfold corr at *
  simp only [Nat.add_zero, Nat.zero_add, Nat.add_assoc, show 1 + 1 = (2 : ℕ) by rfl,
    show coeff 0 = 3/5 by rfl, show coeff 1 = -(13/40)*(3/5) by rfl] at h₀ h₁ h₂ ⊢
  refine ⟨?_, sum_recur 0, ?_⟩
  · linarith only [h₀, h₁, hr]
  · linarith only [h₀, h₁, h₂, hs]

theorem mean_from_recurrence : corr 0 = 444/1075 := by
  obtain ⟨h₁,h₂,h₀⟩ := mean_recurrence
  linarith only [h₁,h₂,h₀]

theorem mean_eq_corr : Real.circleAverage (fun z => ‖contour z‖^2) 0 1 = corr 0 :=
  contour_mean.trans mean_from_recurrence.symm

end QuantumLearning.WordContour

end

end Papers.quantum_learning_and_measurement
