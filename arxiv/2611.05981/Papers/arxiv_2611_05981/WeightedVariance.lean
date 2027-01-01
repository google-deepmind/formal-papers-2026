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

public import Papers.arxiv_2611_05981.TypicalConnectivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted solution-count cutoff in Lemma 2.8

Chebyshev controls the lower tail of the weighted count, and Markov controls
the upper tail of the sum of squared weights. On the intersection of these
events, Cauchy–Schwarz and the ratio estimate imply the required count.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset

/-- The two tail bounds in Appendix A, combined pointwise before summation.
Only a bound on the second moment about `a` is needed. -/
theorem chebyshev_markov {Ω : Type*} [Fintype Ω] (p W V : Ω → ℝ)
    (P : Ω → Prop) [DecidablePred P] {a b N : ℝ}
    (hp : ∀ d, 0 ≤ p d) (ha : 0 < a) (hb : 0 < b) (hN : 0 < N)
    (hv : ∀ d, 0 ≤ V d) (hmean : ∑ d, p d * V d = b)
    (hvar : (∑ d, p d * (W d - a) ^ 2) ≤ a ^ 2 / (10 * N))
    (hgood : ∀ d, a / 2 ≤ W d → V d ≤ 10 * N * b → P d) :
    (∑ d with ¬ P d, p d) ≤ 1 / (2 * N) := by
  have hpoint (d : Ω) :
      (if ¬ P d then (1 : ℝ) else 0) ≤
        4 / a ^ 2 * (W d - a) ^ 2 + 1 / (10 * N * b) * V d := by
    have hleft : 0 ≤ 4 / a ^ 2 * (W d - a) ^ 2 := by positivity
    have hright : 0 ≤ 1 / (10 * N * b) * V d := mul_nonneg (by positivity) (hv d)
    split
    · next hbad =>
      by_cases hw : a / 2 ≤ W d
      · have hlarge := lt_of_not_ge (fun h ↦ hbad (hgood d hw h))
        refine le_add_of_nonneg_of_le hleft ?_
        rw [div_mul_eq_mul_div, one_mul]
        exact (one_le_div (by positivity)).mpr hlarge.le
      · refine le_add_of_le_of_nonneg ?_ hright
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        have hs := pow_le_pow_left₀ (show 0 ≤ a / 2 by positivity)
          (show a / 2 ≤ a - W d by linarith) 2
        linarith
    · exact add_nonneg hleft hright
  calc
    _ ≤ 4 / a ^ 2 * (∑ d, p d * (W d - a) ^ 2) +
        1 / (10 * N * b) * (∑ d, p d * V d) := by
      rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun d _ ↦ ?_
      have h := mul_le_mul_of_nonneg_left (hpoint d) (hp d)
      rw [mul_ite, mul_one, mul_zero, mul_add, mul_left_comm (p d), mul_left_comm (p d)] at h
      exact h
    _ ≤ 4 / a ^ 2 * (a ^ 2 / (10 * N)) + 1 / (10 * N * b) * b := by
      rw [hmean]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hvar (by positivity)) _
    _ = 1 / (2 * N) := by field_simp; ring

open scoped Classical in
/-- Appendix A, reduction of the cutoff probability to the weighted variance.
Here `a` and `b` represent the first moments of `W` and `V`, respectively. -/
theorem cutoff_of_variance {n k m : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (W V : FormulaDraw n k m → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hv : ∀ d, 0 ≤ V d) (hcs : ∀ d, W d ^ 2 ≤ (drawSolutions d).card * V d)
    (hmean : ∑ d, drawMass hkn d * V d = b)
    (hratio : (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m * b ≤
      Real.exp (m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2) * a ^ 2)
    (hvar : (∑ d, drawMass hkn d * (W d - a) ^ 2) ≤ a ^ 2 / (10 * n)) :
    (∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d) ≤ 1 / (2 * (n : ℝ)) := by
  refine chebyshev_markov (drawMass hkn) W V CountCut (fun d ↦ (drawMass_pos hkn d).le)
    ha hb (Nat.cast_pos.mpr hn) hv hmean hvar ?_
  intro d hw hv'
  have h := ((pow_le_pow_left₀ (by positivity) hw 2).trans (hcs d)).trans
    (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _))
  have hsq : a ^ 2 ≤ 4 * ((drawSolutions d).card : ℝ) * (10 * n * b) := by linarith
  unfold CountCut cutoffFactor
  apply le_of_mul_le_mul_right _ hb
  refine hratio.trans ((mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans_eq ?_)
  ring

end

end Papers.arxiv_2611_05981.Weighted
