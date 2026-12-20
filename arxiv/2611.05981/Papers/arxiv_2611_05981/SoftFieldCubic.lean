module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SoftFieldTest
import Mathlib.Tactic.Linarith

/-!
# Algebra of symmetric sixth-power damping
-/

namespace Papers.arxiv_2611_05981.SoftField

public section

noncomputable section

open Real

variable {a b u : ℝ}

private theorem base_bound (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (he : (1 - a) * (1 - b) = u) (hu : u ≤ 1 / 4) :
    a * b ≤ 1 - 3 * u := by
  have hp := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  rw [he] at hp
  have hh : 4 * u ≤ 1 - a + (1 - b) := by
    have hn : 0 ≤ 1 - a + (1 - b) := add_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    have hs : (4 * u) ^ 2 ≤ (1 - a + (1 - b)) ^ 2 := by
      linarith only [sq_nonneg (a - b), he, mul_le_mul_of_nonneg_left hu hp]
    exact le_of_sq_le_sq hs hn
  linarith only [hh, he]

private theorem fraction_bound (ha : 0 ≤ a) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4))
    (he : a ≤ 1 - 3 * u) :
    a ^ 3 * (1 + 15 * u + 15 * u ^ 2 + u ^ 3) / (1 - u) ^ 6 ≤
      a ^ 3 + 21 * a * u := by
  have hp : 0 < 1 - u := by linarith only [hu.2]
  have h : a * (1 + u ^ 2) ≤ (1 - u) ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 + u ^ 2),
      sq_nonneg u, pow_nonneg hu.1 3]
  have hh : a ^ 2 * (1 + u ^ 2) ≤ (1 - u) ^ 6 := by
    linarith only [pow_le_pow_left₀ (by positivity) h 2, mul_nonneg (sq_nonneg a)
      (pow_nonneg hu.1 4), sq_nonneg (a * u)]
  have hpoly : 1 + 15 * u + 15 * u ^ 2 + u ^ 3 - (1 - u) ^ 6 ≤
      21 * u * (1 + u ^ 2) := by
    linarith only [pow_nonneg hu.1 4, pow_nonneg hu.1 6,
      mul_le_mul_of_nonneg_right hu.2 (pow_nonneg hu.1 4), sq_nonneg (a * u)]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hpoly (pow_nonneg ha 3),
    mul_le_mul_of_nonneg_left hh (mul_nonneg ha hu.1)]

private theorem cube_factor (ha : a ∈ Set.Icc (0 : ℝ) 1) : 3 * a * (1 - a) ≤ 1 - a ^ 3 := by
  linarith only [mul_nonneg (sq_nonneg (1 - a)) (sub_nonneg.mpr ha.2)]

theorem cubic_small (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (he : (1 - a) * (1 - b) = u) (hu : u ≤ 1 / 4) :
    (a * b) ^ 3 * (1 + 15 * u + 15 * u ^ 2 + u ^ 3) / (1 - u) ^ 6 ≤
      a ^ 3 * b ^ 3 + 7 / 3 * (1 - a ^ 3) * (1 - b ^ 3) := by
  have hp := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  rw [he] at hp
  refine (fraction_bound (mul_nonneg ha.1 hb.1) ⟨hp, hu⟩ (base_bound ha hb he hu)).trans ?_
  have h := mul_le_mul (cube_factor ha) (cube_factor hb)
    (mul_nonneg (mul_nonneg (by norm_num) hb.1) (sub_nonneg.mpr hb.2))
    (sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2))
  rw [← he]
  linarith only [h]

private theorem large_pair (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hla : a ≤ 1 / 2) (hlb : b ≤ 3 / 4) :
    1 ≤ a ^ 3 * b ^ 3 + 7 / 3 * (1 - a ^ 3) * (1 - b ^ 3) := by
  have h₁ : 7 / 8 ≤ 1 - a ^ 3 := by linarith only [pow_le_pow_left₀ ha.1 hla 3]
  have h₂ : 37 / 64 ≤ 1 - b ^ 3 := by linarith only [pow_le_pow_left₀ hb.1 hlb 3]
  linarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁]),
    mul_nonneg (pow_nonneg ha.1 3) (pow_nonneg hb.1 3)]

theorem cubic_large (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hu : 1 / 4 ≤ (1 - a) * (1 - b)) :
    1 ≤ a ^ 3 * b ^ 3 + 7 / 3 * (1 - a ^ 3) * (1 - b ^ 3) := by
  rcases le_total a (1 / 2) with h | h
  · refine large_pair ha hb h ?_
    linarith only [hu, mul_nonneg ha.1 (sub_nonneg.mpr hb.2)]
  have hb' : b ≤ 1 / 2 := by
    linarith only [hu, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hb.2)]
  have ha' : a ≤ 3 / 4 := by linarith only [hu, mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
  linarith only [large_pair hb ha hb' ha']

end

end

end Papers.arxiv_2611_05981.SoftField
