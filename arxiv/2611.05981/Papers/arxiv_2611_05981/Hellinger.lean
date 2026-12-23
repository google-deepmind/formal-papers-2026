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

public import Papers.arxiv_2611_05981.PinBit

/-!
# Squared Hellinger distance for Boolean observations
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {p q x y : ℝ}

/-- Contribution of two nonnegative weights to the squared Hellinger discrepancy. -/
@[expose] def gap (x y : ℝ) := (√x - √y) ^ 2

/-- Squared Hellinger discrepancy of Bernoulli laws. -/
@[expose] def hd (p q : ℝ) := gap p q + gap (1 - p) (1 - q)

theorem gap_nonneg (x y : ℝ) : 0 ≤ gap x y := sq_nonneg _

theorem hd_nonneg (p q : ℝ) : 0 ≤ hd p q := add_nonneg (gap_nonneg _ _) (gap_nonneg _ _)

theorem gap_comm (x y : ℝ) : gap x y = gap y x := sub_sq_comm _ _

theorem hd_comm (x y : ℝ) : hd x y = hd y x := by rw [hd, hd, gap_comm x, gap_comm (1 - x)]

theorem hd_sum (p q : ℝ) : hd p q = ∑ b, gap (signed p b) (signed q b) := by
  simp [hd, signed]

theorem hd_signed (p q : ℝ) (s : Bool) : hd (signed p s) (signed q s) = hd p q := by
  cases s <;> simp [hd, signed, add_comm]

theorem gap_linear (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap x y = x + y - 2 * √x * √y := by
  rw [gap, sub_sq, sq_sqrt hx, sq_sqrt hy]
  ring

theorem gap_sum (hx : 0 ≤ x) (hy : 0 ≤ y) : gap x y ≤ x + y := by
  rw [gap_linear hx hy]
  exact sub_le_self _ (by positivity)

theorem gap_abs (hx : 0 ≤ x) (hy : 0 ≤ y) : gap x y ≤ |x - y| := by
  rw [gap_linear hx hy]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg x),
      mul_self_sqrt hx]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith only [mul_le_mul_of_nonneg_right (sqrt_le_sqrt h) (sqrt_nonneg y),
    mul_self_sqrt hy]

theorem gap_mul (hx : 0 ≤ x) (p q : ℝ) : gap (x * p) (x * q) = x * gap p q := by
  rw [gap, gap, sqrt_mul hx, sqrt_mul hx, ← mul_sub, mul_pow, sq_sqrt hx]

theorem gap_triangle (x y z : ℝ) : gap x z ≤ 2 * (gap x y + gap y z) := by
  unfold gap
  linarith only [sq_nonneg (√x + √z - 2 * √y)]

theorem hd_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    hd p q ≤ 2 := by
  unfold hd
  linarith only [gap_sum hp.1 hq.1, gap_sum (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)]

theorem sq_le_hd (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (p - q) ^ 2 ≤ hd p q := by
  have hsq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a - b) ^ 2 ≤ 2 * (a + b) * gap a b := by
    calc
      _ = (√a + √b) ^ 2 * gap a b := by
        rw [gap, ← mul_pow, ← sq_sub_sq, sq_sqrt ha, sq_sqrt hb]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (gap_nonneg _ _)
        linarith only [sq_nonneg (√a - √b), sq_sqrt ha, sq_sqrt hb]
  have h := hsq p q hp.1 hq.1
  have h' := hsq (1 - p) (1 - q) (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  unfold hd
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ 1 - p + (1 - q) from add_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)),
    mul_le_mul_of_nonneg_left h' (add_nonneg hp.1 hq.1),
    mul_nonneg (sq_nonneg (p + q - 1)) (add_nonneg (gap_nonneg p q)
      (gap_nonneg (1 - p) (1 - q)))]

end

end

end Papers.arxiv_2611_05981.Ordinary
