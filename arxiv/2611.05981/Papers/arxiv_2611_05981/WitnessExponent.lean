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

public import Papers.arxiv_2611_05981.WitnessChoices

/-!
# The finite leading exponent and remainder of the conditional first moment
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open Filter ForcingDrift
open scoped Topology

/-- Exponent after bounding the two binomial coefficients and the column product. -/
@[expose] def exponent (s q r l h : ℕ) (t ρ N u T D κ : ℝ) :=
  (q * (1 - log (q / N)) + 2 * exp (-t) * q) + s * line (r / (s : ℝ)) +
    (q * log (exp u - 1) + (2 + log l + l * price (N * ρ))) + cost q l h t ρ N T D κ

/-- All terms outside the pressure function, including the finite-population
correction from the two-true-literal intensity. -/
@[expose] def loss (q l h : ℕ) (t ρ N T D κ : ℝ) :=
  2 * exp (-t) * q + (2 + log l) + l * ρ / 2 + T * κ * N +
    overhead T * (N / t) + 25 * exp (-T) * N +
    (T + D) * h + exp (-D) * (q * t + twins l ρ)

theorem cap_exponent (hs : Shape q (q + r) ρ N u) (hp : exp (-t) ≤ 1 / 2)
    (hm : N = n * exp (-t)) (hq : 0 < q) (hs' : 0 < s) (hr : r ≤ s)
    (h : ℕ) (T D κ : ℝ) :
    momentCap n s q r h t ρ N u T D κ ≤
      exp (exponent s q r (q + r) h t ρ N u T D κ) := by
  have ha := choose_forced s (exp_pos _).le hp hs.size hm hq
  have hb := choose_active hs' hr
  have hu := sub_pos.mpr (one_lt_exp_iff.mpr hs.positive)
  have hc := coupon_pos (div_pos hs.rate hs.positive)
    (lt_of_le_of_lt (hs.identity.trans_le hs.upper) (by norm_num))
  have he := mul_le_mul_of_nonneg_left hs.coupon_le (pow_nonneg hu.le q)
  have hd := mul_le_mul ha hb (Nat.cast_nonneg _) (exp_pos _).le
  have hf := mul_le_mul_of_nonneg_right
    (mul_le_mul hd he (by positivity) (by positivity)) (exp_pos (cost q (q + r) h t ρ N T D κ)).le
  rw [exponent, exp_add, exp_add, exp_add, exp_add (q * log (exp u - 1)),
    exp_nat_mul _ q, exp_log hu]
  refine le_trans (le_of_eq ?_) hf
  unfold momentCap perPair
  ring

theorem twins_eq (hl : 0 < l) (ρ : ℝ) :
    twins l ρ = ((l : ℝ) ^ 2 - l) / 2 * ρ := by
  have he : (l.choose 2 : ℝ) * 2 = l * ((l : ℝ) - 1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ l from hl)]
    exact_mod_cast (show l.choose 2 * 2 = l * (l - 1) by
      simpa using Nat.choose_mul (n := l) (show 1 ≤ 2 by norm_num))
  unfold twins
  rw [show (l.choose 2 : ℝ) = ((l : ℝ) ^ 2 - l) / 2 by linarith only [he]]

theorem exponent_eq (hs : Shape q (q + r) ρ N u) (hs' : 0 < s) (h : ℕ)
    (t T D κ : ℝ) :
    exponent s q r (q + r) h t ρ N u T D κ =
      N * upper (N * ρ) (q / N) (s / N) (r / (s : ℝ)) +
        loss q (q + r) h t ρ N T D κ := by
  have hn := hs.size
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs'
  have he : q / N + s / N * (r / (s : ℝ)) = u := by
    rw [hs.ratio, Nat.cast_add]
    field_simp
  have hu : (↑(q + r : ℕ) : ℝ) = N * u := by
    rw [hs.ratio, mul_div_cancel₀ _ hn.ne']
  have hq : N * (q / N) = q := mul_div_cancel₀ _ hn.ne'
  have hv : N * (s / N) = s := mul_div_cancel₀ _ hn.ne'
  rw [exponent, upper, he, cost, loss, twins_eq hs.columns, hu]
  linear_combination (log (q / N) - 1 - log (exp u - 1)) * hq - line (r / (s : ℝ)) * hv

theorem cap_upper (hs : Shape q (q + r) ρ N u) (hp : exp (-t) ≤ 1 / 2)
    (hm : N = n * exp (-t)) (hq : 0 < q) (hs' : 0 < s) (hr : r ≤ s)
    (h : ℕ) (T D κ : ℝ) :
    momentCap n s q r h t ρ N u T D κ ≤
      exp (N * upper (N * ρ) (q / N) (s / N) (r / (s : ℝ)) +
        loss q (q + r) h t ρ N T D κ) := by
  rw [← exponent_eq hs hs']
  exact cap_exponent hs hp hm hq hs' hr h T D κ

end

end

end Papers.arxiv_2611_05981.Witness
