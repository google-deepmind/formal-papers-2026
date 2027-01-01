/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Four.ProgressionBounds

/-!
# Normalizing the geometric cuts

Here `q` is the square of the amplitude and `m` is either one or two.
The estimates also give the limit of the normalization factor directly,
without assuming an extremizer exists.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

/-- Factor multiplying the edges of the optimal cut. -/
def cutScale (R q : ℝ) : ℝ := R / (R + 1) * q

/-- Missing area of the first polygon. -/
def firstLoss (n : ℕ) (R q m : ℝ) : ℝ :=
  m * (cutScale R q ^ 2 * mergedSum n) / 2

/-- Missing area of either square. -/
def squareLoss (n : ℕ) (q m : ℝ) : ℝ := m * (q * singleSum n) / 2

/-- Fraction of the coefficient of `xyz` left by the cuts. -/
def retained (n : ℕ) (R q m : ℝ) : ℝ :=
  1 - m * (cutScale R q * q * mergedSum n) / (R + 1)

variable {n : ℕ} {R q m ε : ℝ}

theorem scale_bounds (hR : 1 < R) (hq : 0 < q) :
    q / 2 ≤ cutScale R q ∧ cutScale R q ≤ q := by
  have hp : 0 < R + 1 := by linarith
  rw [cutScale, div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith

theorem firstLoss_lower (hR : 1 < R) (hq : 0 < q) (hm : 1 ≤ m) (n : ℕ) :
    m * q ^ 2 * n ^ 3 / 12 ≤ firstLoss n R q m := by
  have hp : 0 ≤ m := by linarith
  have h := pow_le_pow_left₀ (by positivity) (scale_bounds hR hq).1 2
  calc
    _ = m * ((q / 2) ^ 2 * ((2 * (n : ℝ)^3) / 3)) / 2 := by ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul h (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n] : 2 * (n : ℝ)^3 / 3 ≤
          (2 * (n : ℝ)^3 + n) / 3) (merged_lower n)) (by positivity) (by positivity)) hp)
          (by norm_num)

/-- Equality of the scaled triple loss and twice the first area deficit. -/
theorem optimal_loss (hR : 1 < R) (q m : ℝ) (n : ℕ) :
    R * (1 - retained n R q m) = 2 * firstLoss n R q m := by
  have h : R + 1 ≠ 0 := by linarith
  unfold retained firstLoss cutScale
  field_simp
  ring

/-- Squared amplitude in (4.7) and its variant for the two cuts. -/
def amplitudeSq (n : ℕ) (ε m : ℝ) : ℝ := ε / (2 * m * n)

theorem amplitude_pos (hn : 2 ≤ n) (hε : 0 < ε) (hm : 1 ≤ m) :
    0 < amplitudeSq n ε m := by
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by linarith
  unfold amplitudeSq
  positivity

theorem fits_of_amplitude (hn : 2 ≤ n) (hm : 1 ≤ m) (hε : 0 < ε)
    (hsmall : ε * 4 ^ n ≤ 1) :
    2 * Real.sqrt (amplitudeSq n ε m) * 2 ^ n ≤ 1 := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hq := amplitude_pos hn hε hm
  have hp : 0 < m * n := by nlinarith
  have le : (2 * Real.sqrt (amplitudeSq n ε m) * 2 ^ n) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hq.le, ← pow_mul, mul_comm n 2, pow_mul,
      show (2 : ℝ)^2 = 4 by norm_num, amplitudeSq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : (0 : ℝ) ≤ n)]
  exact le_of_sq_le_sq le zero_le_one

theorem firstLoss_gain (hn : 2 ≤ n) (hR : 1 < R) (hm : 1 ≤ m) (hm' : m ≤ 2)
    (hε : 0 < ε) :
    ε ^ 2 * n / 96 ≤ firstLoss n R (amplitudeSq n ε m) m := by
  have hp : 0 < m := by linarith
  have hu : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine le_trans ?_ (firstLoss_lower hR (amplitude_pos hn hε hm) hm n)
  unfold amplitudeSq
  field_simp
  linarith

theorem squareLoss_bound (hn : 2 ≤ n) (hm : 1 ≤ m) (hε : 0 < ε) :
    squareLoss n (amplitudeSq n ε m) m ≤ ε := by
  have hp : 0 < m := by linarith
  have hu : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ m * (amplitudeSq n ε m * (3 * n)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (single_bound n) (amplitude_pos hn hε hm).le) hp.le)
        (by norm_num)
    _ = 3 * ε / 4 := by unfold amplitudeSq; field_simp; ring
    _ ≤ ε := by linarith

theorem retained_bounds (hn : 2 ≤ n) (hR : 1 < R) (hm : 1 ≤ m) (hε : 0 < ε)
    (hsmall : ε * 4 ^ n ≤ 1) :
    1 - ε ≤ retained n R (amplitudeSq n ε m) m ∧
      retained n R (amplitudeSq n ε m) m ≤ 1 := by
  have hp : 0 < m := by linarith
  have hu : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have le : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    apply le_trans _ hsmall
    have ht := pow_le_pow_left₀ hu.le le 2
    rw [← pow_mul, mul_comm n, pow_mul, show (2 : ℝ)^2 = 4 by norm_num] at ht
    exact mul_le_mul_of_nonneg_left ht hε.le
  let q := amplitudeSq n ε m
  have hq : 0 < q := amplitude_pos hn hε hm
  have hlow : 0 < cutScale R q :=
    lt_of_lt_of_le (by positivity) (scale_bounds hR hq).1
  have hm0 : 0 ≤ mergedSum n := le_trans (by positivity) (merged_lower n)
  have hbound : m * (cutScale R q * q * mergedSum n) ≤ ε := by
    calc
      _ ≤ m * (q * q * (n : ℝ) ^ 4) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_right (scale_bounds hR hq).2 hq.le)
          (merged_upper n) hm0 (by positivity)) hp.le
      _ = ε * (ε * n ^ 2) / (4 * m) := by unfold q amplitudeSq; field_simp; ring
      _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hr : 0 < R + 1 := by linarith
  change 1 - ε ≤ retained n R q m ∧ retained n R q m ≤ 1
  rw [retained]
  exact ⟨sub_le_sub_left (le_trans (div_le_self (by positivity) (by linarith)) hbound) _,
    sub_le_self _ (by positivity)⟩

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
