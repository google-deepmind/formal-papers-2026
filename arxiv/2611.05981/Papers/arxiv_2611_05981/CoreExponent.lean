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

public import Papers.arxiv_2611_05981.CoreDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential cost of passing from planted assignments to random solutions
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}

open Obstruction

theorem eventual_loss :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ≤ 1 / (2 * k ^ 30 : ℝ) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 33
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  filter_upwards [ht.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_gt_atTop 0] with k h hk
  rw [inv_pow] at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem loss_bound
    (he : (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ≤ 1 / (2 * k ^ 30 : ℝ))
    (hm : (m : ℝ) ≤ 2 ^ k * n) :
    m * (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ^ 2 ≤ 1 / (2 * (k : ℝ) ^ 30) * n := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (by positivity)) (by positivity)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)))
  exact le_of_eq (by field_simp)

theorem finite_cost
    (he : (k : ℝ) ^ 3 * ((2 : ℝ) ^ k)⁻¹ ≤ 1 / (2 * k ^ 30 : ℝ))
    (hm : (m : ℝ) ≤ 2 ^ k * n) :
    3 * sqrt m * (3 * slack n k) * cutoffFactor n k m ≤
      (360 * 2 ^ k) * ((n : ℝ) + 1) ^ 2 * exp (-(1 / (2 * (k : ℝ) ^ 30)) * n) := by
  have hs : sqrt m ≤ m := by
    rw [sqrt_le_self_iff]
    exact_mod_cast Nat.eq_zero_or_pos m
  rw [slack, cutoffFactor, show ∀ s r : ℝ,
    3 * sqrt m * (3 * s) * (40 * (n : ℝ) * r) = (360 * sqrt m * n) * (s * r) by
      intros; ring, ← exp_add]
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hs.trans hm) (by norm_num : (0 : ℝ) ≤ 360))
        (Nat.cast_nonneg n)).trans ?_
    rw [show (360 : ℝ) * (2 ^ k * n) * n = 360 * 2 ^ k * (n : ℝ) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right zero_le_one) 2) (by positivity)
  · refine (add_le_add le_rfl (loss_bound he hm)).trans_eq ?_
    ring

theorem transfer_cost :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (α : ℝ) (m : ℕ),
      sharp k ≤ α → α ≤ countDensity k → m = ⌊α * n⌋₊ →
      cutMass h (deficient (m := m)) ≤ exp (-(1 / (2 * (k : ℝ) ^ 35)) * n) := by
  filter_upwards [uniform_failure, eventually_large, eventual_loss] with k hf hk he
  have hp := hk.kpos
  have hlt : 1 / (2 * (k : ℝ) ^ 35) < 1 / (2 * (k : ℝ) ^ 30) :=
    one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left
      (pow_lt_pow_right₀ (by linarith only [wide hk]) (by decide)) (by norm_num))
  filter_upwards [hf, absorb (360 * 2 ^ k) (by positivity) 2 hlt] with n hf' ht
  intro h α m hl hu hm
  obtain ⟨hs, ha, hb⟩ := floor_supercritical hk h hl hu hm
  have hn := hp.trans_le (Nat.cast_le.mpr h)
  have hd := (div_le_iff₀ hn).mp (hb.trans ((count_le hk).trans (sub_le_self _ zero_le_one)))
  exact (hf' h m hs ha).trans ((finite_cost he hd).trans ht)

end

end

end Papers.arxiv_2611_05981.CoreLaw
