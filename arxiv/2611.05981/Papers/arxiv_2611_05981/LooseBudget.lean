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

public import Papers.arxiv_2611_05981.LooseRun
public import Papers.arxiv_2611_05981.ObstructionBound

/-!
# Integer budgets and logarithmic bounds for the exploration
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

open Filter

variable {k n : ℕ}

theorem rounds_lower (hk : 2 ≤ k) :
    (n : ℝ) ^ 16 < (k : ℝ) ^ (rounds n k + 1) := by
  exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < k from hk) (n ^ 16)

theorem rounds_tail (hk : 2 ≤ k) :
    (n : ℝ) ^ 8 ≤ sqrt k ^ (rounds n k + 1) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, pow_right_comm (sqrt k), sq_sqrt (by positivity)]
  exact (rounds_lower hk).le

theorem rounds_upper (k : ℕ) (hn : 0 < n) :
    (rounds n k : ℝ) * log k ≤ 16 * log n := by
  have h : (k : ℝ) ^ rounds n k ≤ (n : ℝ) ^ 16 := by
    exact_mod_cast Nat.pow_log_le_self k (pow_ne_zero 16 hn.ne')
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, log_zero, mul_zero]
    exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hn))
  have he := Real.log_le_log (by positivity) h
  rw [log_pow, log_pow] at he
  norm_num at he
  exact he

theorem rounds_le (hk : Scale k) (hn : 0 < n) :
    (rounds n k : ℝ) ≤ log n := by
  have hl := hk.lpos
  have hb := mul_le_mul_of_nonneg_left (show 16 ≤ log k by linarith only [hk.hl])
    (Nat.cast_nonneg (α := ℝ) (rounds n k))
  linarith only [hb, rounds_upper k hn]

theorem cap_tail (n : ℕ) : (n : ℝ) ^ 8 ≤ (4 : ℝ) ^ cap n := by
  have he : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine (pow_le_pow_left₀ (by positivity) he 8).trans_eq ?_
  rw [cap, pow_right_comm, pow_mul]
  norm_num

/-- Conditions on n for the deterministic size bound and for Lemma 3.5. -/
structure Budget (n k : ℕ) : Prop where
  pos : 0 < n
  size : 1 + (rounds n k : ℝ) * log k ^ 6 + k * log k ^ 6 ≤ sizeLimit n k
  lower : 2 * tilt k * log k ≤ ((rounds n k + 1 : ℕ) : ℝ)
  upper : ((rounds n k + 1 : ℕ) : ℝ) + 1 ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊))

theorem eventual_budget (hk : Scale k) : ∀ᶠ n : ℕ in atTop, Budget n k := by
  have hp := hk.kpos
  have hl := hk.lpos
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let D := 16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop
    ((1 + (k : ℝ) * log k ^ 6) / (16 * log k ^ 5)),
    ht.eventually_ge_atTop (2 * tilt k * log k * log k / 16),
    log_size (show 0 < 2 * D by unfold D; positivity)] with n hn hs hb hu
  refine ⟨hn, ?_, ?_, ?_⟩
  · change _ ≤ log n at hs
    have he := (div_le_iff₀ (by positivity)).mp hs
    have hg := mul_le_mul_of_nonneg_right (rounds_upper k hn) (pow_nonneg hl.le 5)
    unfold sizeLimit
    linarith only [he, hg]
  · change _ ≤ log n at hb
    have he := Real.log_le_log (by positivity) (rounds_lower (n := n) hk.hk).le
    rw [log_pow, log_pow] at he
    apply le_of_mul_le_mul_right _ hl
    norm_num at he
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [(div_le_iff₀ (by norm_num)).mp hb, he]
  · rw [Nat.cast_add, Nat.cast_one]
    change _ ≤ (n : ℝ) / D
    rw [show (n : ℝ) / D = 2 * ((n : ℝ) / (2 * D)) by ring]
    linarith only [rounds_le hk hn, hu, log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]

end

end

end Papers.arxiv_2611_05981.Looseness
