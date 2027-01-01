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

public import Papers.arxiv_2611_05981.CoreExpansion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clause densities for rigidity, with the full floor in the sharper threshold
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open ForcingDrift Filter
open scoped NNReal

variable {k n m : ℕ} {α : ℝ}

/-- Lower endpoint in the quantitative core theorem, Theorem 5.1. -/
@[expose] def sharp (k : ℕ) := ((2 : ℝ) ^ k - 1) / k * threshold k 7

/-- Upper endpoint of the window in Theorem 1.3. -/
@[expose] def rigidityDensity (k : ℕ) := (2 : ℝ) ^ k / k * threshold k 8

theorem clauses_ge (k : ℕ) : (k : ℝ) ≤ 2 ^ k - 1 := by
  rw [le_sub_iff_add_le]
  exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)

theorem count_le (hk : Large k) : countDensity k ≤ (2 : ℝ) ^ k - 1 := by
  rw [countDensity, ite_eq_left hk.hk]
  have h : 4 ≤ (2 : ℝ) ^ k :=
    (show (4 : ℝ) = 2 ^ 2 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hk.hk)
  have hl : log 2 - 1 / log k ≤ 3 / 4 :=
    by linarith only [log_two_lt_d9, one_div_pos.mpr hk.lpos]
  linarith only [h, mul_le_mul_of_nonneg_left hl (show 0 ≤ (2 : ℝ) ^ k by positivity)]

theorem threshold_large (hk : Large k) : 1 ≤ threshold k 6 := by
  have hb := base_pos hk
  have hl := hk.lpos
  have hu := hk.bpos
  have hp := hk.eps_pos
  unfold threshold
  exact le_trans (le_add_of_nonneg_left hb.le)
    (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

theorem sharp_le (hk : Large k) : sharp k ≤ rigidityDensity k := by
  have ht : threshold k 7 ≤ threshold k 8 := by
    unfold threshold
    linarith only [hk.eps_pos]
  have h : 0 ≤ threshold k 7 := by
    have hh := threshold_large hk
    unfold threshold at *
    linarith only [hh, hk.eps_pos]
  exact mul_le_mul (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hk.kpos.le)
    ht h (by positivity)

theorem floor_range (hk : Large k) (h : k ≤ n) (hl : sharp k ≤ α)
    (hu : α ≤ countDensity k) (hm : m = ⌊α * n⌋₊) :
    ((2 : ℝ) ^ k - 1) / k * threshold k 6 ≤ (m : ℝ) / n ∧ (m : ℝ) / n ≤ countDensity k := by
  have hp := hk.kpos
  have hn := hp.trans_le (Nat.cast_le.mpr h)
  have ht := (le_div_iff₀ hp).mpr (show 1 * (k : ℝ) ≤ 2 ^ k - 1 by
    rw [one_mul]
    exact clauses_ge _)
  have he := (one_div_le_one_div_of_le hp (Nat.cast_le.mpr h)).trans (eps_bounds hk).1
  have hb := he.trans (le_mul_of_one_le_left hk.eps_pos.le ht)
  have hs : ((2 : ℝ) ^ k - 1) / k * threshold k 6 + 1 / n ≤ α := by
    refine le_trans (add_le_add le_rfl hb) (le_trans ?_ hl)
    rw [sharp, ← mul_add]
    exact le_of_eq (by unfold threshold; ring)
  have ha := (one_le_mul_of_one_le_of_one_le ht (threshold_large hk)).trans
    ((le_add_of_nonneg_right (by positivity)).trans hs)
  rw [hm]
  refine ⟨?_, (div_le_iff₀ hn).mpr ((Nat.floor_le (by
    exact mul_nonneg (zero_le_one.trans ha) hn.le)).trans
      (mul_le_mul_of_nonneg_right hu hn.le))⟩
  have hr : α ≤ (⌊α * n⌋₊ : ℝ) / n + 1 / n := by
    rw [← add_div, le_div_iff₀ hn]
    exact (Nat.lt_floor_add_one _).le
  exact le_of_add_le_add_right (hs.trans hr)

theorem floor_supercritical (hk : Large k) (h : k ≤ n) (hl : sharp k ≤ α)
    (hu : α ≤ countDensity k) (hm : m = ⌊α * n⌋₊) :
    1 ≤ m ∧ Supercritical k (plantRate n k m) ∧ (m : ℝ) / n ≤ countDensity k := by
  obtain ⟨ha, hb⟩ := floor_range hk h hl hu hm
  have hp := hk.kpos
  have hn := hp.trans_le (Nat.cast_le.mpr h)
  have hd := hp.trans_le (clauses_ge k)
  have ht := (le_div_iff₀ hp).mpr (show 1 * (k : ℝ) ≤ 2 ^ k - 1 by
    rw [one_mul]
    exact clauses_ge _)
  refine ⟨?_, promote hk ?_ ?_, hb⟩
  · have hm' := (one_le_mul_of_one_le_of_one_le ht (threshold_large hk)).trans ha
    have hn' := (le_div_iff₀ hn).mp hm'
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp ((mul_pos zero_lt_one hn).trans_le hn'))
  · rw [rate_value]
    field_simp at ha ⊢
    linarith only [ha]
  · have he := hb.trans (count_le hk)
    rw [rate_value]
    field_simp at he ⊢
    linarith only [he]

end

end

end Papers.arxiv_2611_05981.CoreLaw
