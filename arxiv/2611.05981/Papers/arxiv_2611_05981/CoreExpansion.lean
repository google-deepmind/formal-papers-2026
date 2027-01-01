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

public import Papers.arxiv_2611_05981.CoreTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The exponential expansion needed at the upper side of the transition
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}

/-- The displayed threshold in forcing units, with coefficient c on the final term. -/
@[expose] def threshold (k : ℕ) (c : ℝ) :=
  base k + 1 + (log (log k) + 1 / 2) / log k + c * eps k

theorem exp_third {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    exp z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 := by
  have ht := exp_bound' hz hz' (show 0 < 3 by decide)
  norm_num [sum_range_succ, Nat.factorial] at ht
  linarith only [ht, pow_nonneg hz 3]

theorem exp_small {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    exp z ≤ 1 + 2 * z := by
  have ht : 0 < 1 - z := by linarith
  refine (exp_bound_div_one_sub_of_interval hz (by linarith)).trans ?_
  rw [div_le_iff₀ ht]
  nlinarith only [hz, hz']

theorem inv_base (hk : Large k) :
    1 / base k ≤ 1 / log k ∧ 1 / log k ≤ ForcingDrift.delta k / 10 := by
  refine ⟨one_div_le_one_div_of_le hk.lpos (le_add_of_nonneg_right hk.bpos.le), ?_⟩
  rw [ForcingDrift.delta, div_right_comm, div_le_div_iff_of_pos_right hk.lpos]
  linarith only [hk.hb]

theorem expand_base (hk : Large k) :
    base k * exp (1 / base k) ≤ base k + 1 + 1 / (2 * log k) + eps k := by
  have hb := base_pos hk
  have hz : 0 ≤ 1 / base k := by positivity
  have hd := (inv_base hk).1.trans (inv_base hk).2
  have hu := hk.delta_le
  have ht := mul_le_mul_of_nonneg_left (exp_third hz (by linarith)) hb.le
  refine ht.trans ?_
  rw [show base k * (1 + 1 / base k + (1 / base k) ^ 2 / 2 + (1 / base k) ^ 3) =
    base k + 1 + 1 / base k / 2 + (1 / base k) ^ 2 by field_simp]
  have hs := pow_le_pow_left₀ hz (show 1 / base k ≤ ForcingDrift.delta k by linarith) 2
  rw [delta_sq] at hs
  rw [show 1 / (2 * log k) = 1 / log k / 2 by ring]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (inv_base hk).1
    (by norm_num))) hs

theorem expand_correction (hk : Large k) :
    (ForcingDrift.delta k + 4 * eps k) * exp (1 / base k) ≤
      ForcingDrift.delta k + 5 * eps k := by
  have hb := base_pos hk
  have hd := (inv_base hk).1.trans (inv_base hk).2
  have hu := hk.delta_le
  have hp := hk.delta_pos
  have he := hk.eps_pos
  refine (mul_le_mul_of_nonneg_left
    (exp_small (show 0 ≤ 1 / base k by positivity) (by linarith)) (by positivity)).trans ?_
  have ha : ForcingDrift.delta k + 4 * eps k ≤ 2 * ForcingDrift.delta k := by
    rw [← delta_sq]
    nlinarith only [hp, hu]
  have ht := mul_le_mul ha hd (by positivity) (by positivity)
  nlinarith only [ht, delta_sq k, he]

theorem expand_level (hk : Large k) :
    (level k + 4 * eps k) * exp (1 / base k) ≤ threshold k 6 := by
  refine (mul_le_mul_of_nonneg_right (add_le_add_left (level_bounds hk).2 _)
    (exp_pos _).le).trans ?_
  rw [threshold, add_div, show 1 / 2 / log k = 1 / (2 * log k) by ring]
  have hh := expand_correction hk
  unfold ForcingDrift.delta at hh ⊢
  linarith only [expand_base hk, hh]

theorem retain_factor (hk : Large k) :
    exp (-(1 / base k)) ≤ (1 - fraction k) ^ (k - 1) := by
  have hp := hk.kpos
  have hb := base_pos hk
  have hf : 0 < 1 - fraction k := by linarith only [fraction_half hk]
  rw [← log_le_log_iff (exp_pos _) (pow_pos hf _), log_exp, log_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hf)
    (Nat.cast_nonneg _))
  rw [Nat.cast_sub (show 1 ≤ k by have := hk.hk; omega), Nat.cast_one,
    show 1 - (1 - fraction k)⁻¹ = -fraction k / (1 - fraction k) by field_simp; ring,
    ← mul_div_assoc, le_div_iff₀ hf]
  rw [fraction, ForcingDrift.factor]
  field_simp
  linarith only [base_big hk]

theorem promote (hk : Large k) (ha : threshold k 6 ≤ α) (ha' : α ≤ k) :
    Supercritical k α := by
  have hp : 0 ≤ level k + 4 * eps k := add_nonneg
    ((base_pos hk).le.trans (level_bounds hk).1) (mul_nonneg (by norm_num) hk.eps_pos.le)
  have he := (expand_level hk).trans ha
  have hα := (mul_nonneg hp (exp_pos _).le).trans he
  refine ⟨ha', le_trans ?_ (mul_le_mul_of_nonneg_left (retain_factor hk) hα)⟩
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact he

end

end

end Papers.arxiv_2611_05981.CoreLaw
