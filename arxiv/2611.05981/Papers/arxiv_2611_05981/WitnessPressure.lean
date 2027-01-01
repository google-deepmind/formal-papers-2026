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

public import Papers.arxiv_2611_05981.WitnessTangents
import Mathlib.Tactic.Linarith

/-!
# Strict uniform negativity of the witness exponent
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {a b u x y z p β : ℝ}

/-- The rate Ψ in Lemma 8.11. -/
@[expose] def pressure (β a b : ℝ) :=
  a * (1 - log a) + entropy b - β / 2 * (a + b) ^ 2 +
    a * log (exp (a + b) - 1) + (a + b) * price β

/-- An upper bound suitable for finite counts. The unforced set has size νN. -/
@[expose] def upper (β a ν b : ℝ) :=
  a * (1 - log a) + ν * line b - β / 2 * (a + ν * b) ^ 2 +
    a * log (exp (a + ν * b) - 1) + (a + ν * b) * price β

theorem quadratic (b : ℝ) (hc : b ≤ 1) :
    6 / 7 * (1 + 0.1541508) + (b * 1.2527631 + (1 - b) * 0.3364723) -
      (13 / 34) / 2 * (6 / 7 + b) ^ 2 +
      6 / 7 * (0.7588021 + 3.135716 / (3.135716 - 1) * (6 / 7 + b - 8 / 7)) +
      (6 / 7 + b) * (-0.9614111 - 21 / 13 * 0.481838) < -99 / 2000000 := by
  norm_num
  linarith only [sq_nonneg (b - 0.280566), hc]

theorem upper_neg (hb : 0 ≤ b) (hc : b ≤ 1) :
    upper (13 / 34) (6 / 7) 1 b < -99 / 2000000 := by
  simp only [upper, one_mul]
  have ht : 1 - log (6 / 7) ≤ 1 + 0.1541508 := by
    rw [show (6 : ℝ) / 7 = (7 / 6)⁻¹ by norm_num, log_inv]
    linarith only [ratio_six]
  refine lt_of_le_of_lt ?_ (quadratic b hc)
  exact add_le_add (add_le_add (sub_le_sub
    (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) (line_le hb hc)) le_rfl)
    (mul_le_mul_of_nonneg_left (log_row (by positivity)) (by norm_num)))
    (mul_le_mul_of_nonneg_left price_le (by positivity))

/-- Lemma 8.11, including both endpoints. -/
theorem pressure_bound (hb : 0 ≤ b) (hc : b ≤ 1) :
    pressure (13 / 34) (6 / 7) b < -99 / 2000000 := by
  refine lt_of_le_of_lt ?_ (upper_neg hb hc)
  simp only [pressure, upper, one_mul]
  linarith only [entropy_le_line hb hc]

end

end

end Papers.arxiv_2611_05981.Witness
