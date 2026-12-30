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

public import Papers.quantum_learning_and_measurement.WordBinaryContrast

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Product of the fitted coherences

A single real choice of u is used throughout the sequence. The loss
is charged once, through the sum of the real deficits. The degenerate
case of zero total contrast is included by the convention 0 / 0 = 0.
-/

open Finset
noncomputable section
namespace QuantumLearning.WordBinary

/-- `fraction` is given by `(a + Y) / (1 + (a + Y))`. -/
def fraction (Y : ℝ) : ℝ := (a + Y) / (1 + (a + Y))

/-- `clip` is given by `min s (3/2)`. -/
def clip (s : ℝ) := min s (3/2)

/-- `tune` is given by `clip s / (s * (1 + (a + Y)))`. -/
def tune (s Y : ℝ) := clip s / (s * (1 + (a + Y)))

variable {s Y : ℝ} {z : ℂ}

theorem fraction_range (hY : 0 ≤ Y) : 0 < fraction Y ∧ fraction Y ≤ 1 := by
  have ha := a_pos
  unfold fraction
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem clip_range (hs : 0 ≤ s) : 0 ≤ clip s ∧ clip s ≤ 3/2 :=
  ⟨le_min hs (by norm_num), min_le_right _ _⟩

theorem tune_range (hs : 0 ≤ s) (hY : 0 ≤ Y) :
    0 ≤ tune s Y ∧ tune s Y < 1 ∧ tune s Y / (1 - tune s Y) ≤ 1 / (a + Y) := by
  have ha := a_pos
  have hc := (clip_range hs).1
  have hu : 0 ≤ tune s Y := div_nonneg hc (by positivity)
  have hb : tune s Y ≤ 1 / (1 + (a + Y)) := by
    rcases hs.eq_or_lt with h | h
    · rw [← h, tune, zero_mul, div_zero]
      positivity
    · rw [tune, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hu' := hb.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  refine ⟨hu, hu', ?_⟩
  rw [div_le_div_iff₀ (sub_pos.mpr hu') (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hb
  linarith only [hb]

theorem tune_positive (hs : 0 < s) (hY : 0 ≤ Y) : 0 < tune s Y := by
  have ha := a_pos
  exact div_pos (lt_min hs (by norm_num)) (by positivity)

theorem tuned_norm (hY : 0 ≤ Y) (he : s = 2 * ‖z‖ / (a + Y)) :
    ‖(tune s Y : ℂ) * z‖ = clip s * fraction Y / 2 := by
  have ha := a_pos
  have hs : 0 ≤ s := he.symm ▸ (by positivity : 0 ≤ 2 * ‖z‖ / (a + Y))
  rw [norm_arg (tune_range hs hY).1]
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    norm_num [tune, clip]
  · have hz : ‖z‖ = s * (a + Y) / 2 := by
      rw [eq_div_iff (by positivity)] at he
      linarith only [he]
    rw [hz, tune, fraction]
    field_simp

theorem exponent_eq (hY : 0 ≤ Y) :
    a / fraction Y - 1 - a = -(Y / (a + Y)) := by
  have ha := a_pos
  unfold fraction
  field_simp
  ring

variable {ι : Type*} [Fintype ι] {c d : ι → ℂ}

/-- `loss` is given by `∑ i, (1 - (c i).re)`. -/
def loss (c : ι → ℂ) := ∑ i, (1 - (c i).re)

/-- `score` is given by `2 * ‖∑ i, d i‖ / (a + loss c)`. -/
def score (c d : ι → ℂ) := 2 * ‖∑ i, d i‖ / (a + loss c)

/-- `setting` is given by `tune (score c d) (loss c)`. -/
def setting (c d : ι → ℂ) := tune (score c d) (loss c)

/-- `totalN` is given by `∏ i, N u (c i) (d i)`. -/
def totalN (u : ℝ) (c d : ι → ℂ) := ∏ i, N u (c i) (d i)

/-- `gap` is given by `‖(∏ i, affine u (c i) (d i) (c i + d i)) - (∏ i, affine u (c i) (d i) (c i
- d i))‖ / 2`. -/
def gap (u : ℝ) (c d : ι → ℂ) :=
  ‖(∏ i, affine u (c i) (d i) (c i + d i)) -
    (∏ i, affine u (c i) (d i) (c i - d i))‖ / 2

theorem loss_nonneg (h : ∀ i, Pair (c i) (d i)) : 0 ≤ loss c :=
  sum_nonneg fun i _ => (h i).loss

theorem score_nonneg (h : ∀ i, Pair (c i) (d i)) : 0 ≤ score c d :=
  div_nonneg (by positivity) (add_nonneg a_pos.le (loss_nonneg h))

theorem totalN_pos (h : ∀ i, Pair (c i) (d i)) (u : ℝ) : 0 < totalN u c d :=
  prod_pos fun i _ => zero_lt_one.trans_le ((h i).one_le u)

theorem totalN_upper (h : ∀ i, Pair (c i) (d i)) :
    totalN (setting c d) c d ≤ Real.exp (loss c / (a + loss c)) := by
  obtain ⟨hu, hu', ht⟩ := tune_range (score_nonneg h) (loss_nonneg h)
  have he : loss c / (a + loss c) = ∑ i, (1 - (c i).re) / (a + loss c) := by
    simp only [div_eq_mul_inv, loss, Finset.sum_mul]
  rw [he, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => zero_le_one.trans ((h i).one_le _)) fun i _ => ?_
  apply ((h i).upper hu hu').trans
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_comm, add_le_add_iff_right]
  simpa only [div_mul_eq_mul_div, one_mul] using
    mul_le_mul_of_nonneg_right ht (h i).loss

theorem product_plus (c d : ι → ℂ) (u : ℝ) :
    (∏ i, affine u (c i) (d i) (c i + d i)) =
      Complex.exp (u * ∑ i, d i) / totalN u c d := by
  simp only [affine, interpolate_plus, totalN, Finset.prod_div_distrib,
    Complex.ofReal_prod, Finset.mul_sum, Complex.exp_sum]

theorem product_minus (c d : ι → ℂ) (u : ℝ) :
    (∏ i, affine u (c i) (d i) (c i - d i)) =
      Complex.exp (-(u * ∑ i, d i)) / totalN u c d := by
  simp only [affine, interpolate_minus, totalN, Finset.prod_div_distrib,
    Complex.ofReal_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]

theorem gap_eq (h : ∀ i, Pair (c i) (d i)) (u : ℝ) :
    gap u c d = ‖Complex.sinh (u * ∑ i, d i)‖ / totalN u c d := by
  rw [gap, product_plus, product_minus, ← sub_div, ← Complex.two_sinh, norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (totalN_pos h u)]
  ring

theorem contrast (h : ∀ i, Pair (c i) (d i)) :
    clip (score c d) / 9 ≤ gap (setting c d) c d := by
  have hY := loss_nonneg h
  obtain ⟨hv, hv'⟩ := fraction_range hY
  obtain ⟨hk, hk'⟩ := clip_range (score_nonneg h)
  have ht := visibility hv hv' hk hk'
  rw [exponent_eq hY, Real.exp_neg, ← div_eq_mul_inv,
    ← tuned_norm (z := ∑ i, d i) hY (show score c d = _ from rfl)] at ht
  rw [gap_eq h]
  exact ht.trans (div_le_div₀ (norm_nonneg _) (sinh_lower _)
    (totalN_pos h _) (totalN_upper h))

theorem grid_arithmetic {s κ T : ℝ} (hs : 63 / 64 * κ ≤ s)
    (ht : T ≤ min 1 (21 / 32 * κ)) : T ≤ 2 * clip s / 3 := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp ht
  unfold clip
  rcases le_total s (3/2) with h | h
  · rw [min_eq_left h]
    linarith only [hs, h₂]
  · rw [min_eq_right h]
    linarith only [h₁]

theorem sixth {κ T : ℝ} (h : ∀ i, Pair (c i) (d i))
    (hs : 63 / 64 * κ ≤ score c d) (ht : T ≤ min 1 (21 / 32 * κ)) :
    T / 6 ≤ gap (setting c d) c d := by
  linarith only [contrast h, grid_arithmetic hs ht]


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
