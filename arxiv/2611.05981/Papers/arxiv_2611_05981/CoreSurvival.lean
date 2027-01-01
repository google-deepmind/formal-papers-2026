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

public import Papers.arxiv_2611_05981.CoreFrequencies
public import Papers.arxiv_2611_05981.CoreRates
import Mathlib.Tactic.Linarith

/-!
# Sampling without replacement at finite size
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open Filter
open scoped NNReal

variable {d k n j s : ℕ} {z x t : ℝ}

theorem choose_lower (hz : 0 ≤ z) (hc : z * n ≤ (↑(j + 1 - d : ℕ) : ℝ)) :
    z ^ d * ((n - 1).choose d : ℝ) ≤ j.choose d := by
  have hp : (0 : ℝ) < d.factorial := by positivity
  apply le_of_mul_le_mul_left _ hp
  have ha : (↑d.factorial : ℝ) * (n - 1).choose d ≤ (n : ℝ) ^ d := by
    exact_mod_cast (show d.factorial * (n - 1).choose d ≤ n ^ d by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact (Nat.descFactorial_le_pow _ _).trans
        (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  have hb : (↑(j + 1 - d : ℕ) : ℝ) ^ d ≤ (↑d.factorial : ℝ) * j.choose d := by
    exact_mod_cast (show (j + 1 - d) ^ d ≤ d.factorial * j.choose d by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.pow_sub_le_descFactorial _ _)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ha (pow_nonneg hz _)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hc d).trans hb

theorem power_loss (ht : 0 ≤ t) (hx : t ≤ x) (hx' : x ≤ 1) (d : ℕ) :
    x ^ d - d * t ≤ (x - t) ^ d := by
  have hl : ∑ i ∈ range d, x ^ i * (x - t) ^ (d - 1 - i) ≤ (d : ℝ) := by
    refine le_trans (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_) (by simp)
    exact (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hx) _)
      (pow_le_one₀ (ht.trans hx) hx')).trans (pow_le_one₀ (sub_nonneg.mpr hx) (by linarith))
  have he := geom_sum₂_mul x (x - t) d
  rw [sub_sub_cancel] at he
  linarith only [he, mul_le_mul_of_nonneg_right hl ht]

theorem retained_mean (h : d + 1 ≤ n) (a : ℝ≥0) (hz : 0 ≤ z)
    (hc : z * n ≤ (↑(j + 1 - d : ℕ) : ℝ)) :
    a * z ^ d ≤ mean n d a j := by
  have hp : (0 : ℝ) < (n - 1).choose d :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [mean, ← mul_div_assoc, le_div_iff₀ hp, mul_assoc, mul_comm _ (a : ℝ)]
  exact mul_le_mul_of_nonneg_left (choose_lower hz hc) (NNReal.coe_nonneg _)

open ForcingDrift

theorem intensity (hk : Large k) (hn : 2 * k ≤ n)
    (hn' : (k : ℝ) ^ 3 ≤ eps k * n) {a : ℝ≥0} (ha : Supercritical k a)
    (hs : (1 - fraction k) * n ≤ (s : ℝ)) :
    level k + 3 * eps k ≤ CoreLaw.mean n (k - 1) a (s - 1) := by
  have ht := hk.hk
  have hp := hk.kpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 2 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (k : ℝ) / n ≤ 1 - fraction k := by
    refine le_trans ((div_le_iff₀ hn0).mpr
      (show (k : ℝ) ≤ (1 / 2) * n by linarith)) ?_
    linarith only [fraction_half hk]
  have hg : (1 - fraction k - k / n) * n ≤ (↑(s - 1 + 1 - (k - 1) : ℕ) : ℝ) := by
    have hu : (s : ℝ) ≤ ↑(s - 1 + 1 - (k - 1) : ℕ) + (k : ℝ) := by
      exact_mod_cast (show s ≤ s - 1 + 1 - (k - 1) + k by omega)
    rw [sub_mul, div_mul_cancel₀ _ hn0.ne']
    linarith only [hs, hu]
  have hr := retained_mean (show k - 1 + 1 ≤ n by omega) a (sub_nonneg.mpr hx) hg
  have hw := power_loss (by positivity) hx (sub_le_self _ (fraction_pos hk).le) (k - 1)
  have hb : (a : ℝ) * (↑(k - 1 : ℕ) * (k / (n : ℝ))) ≤ eps k := by
    refine (mul_le_mul ha.1 (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)) (by positivity) hp.le).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn0]
    linarith only [hn']
  exact le_trans (by linarith only [ha.2, hb])
    ((mul_le_mul_of_nonneg_left hw (NNReal.coe_nonneg a)).trans hr)

end

end

end Papers.arxiv_2611_05981.CoreLaw
