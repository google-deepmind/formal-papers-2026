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

public import Papers.arxiv_2611_05981.WitnessExponent

/-!
# Explicit costs of the exponential tilts and the integer energy threshold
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

theorem Shape.column_rate (hs : Shape q l ρ N u) : l * ρ ≤ 3 / 2 :=
  le_trans (mul_le_mul_of_nonneg_right hs.cap hs.rate.le) (by linarith only [hs.upper])

theorem Shape.twins_le (hs : Shape q l ρ N u) : twins l ρ ≤ 3 * N := by
  rw [twins_eq hs.columns]
  have hh := hs.column_rate
  have hp := hs.rate
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg l),
    hs.cap, mul_nonneg (Nat.cast_nonneg l) hp.le, hs.size]

theorem tilt_cost (hs : Shape q l ρ N u) (hq : (q : ℝ) ≤ N) (ht : 1 ≤ t)
    (hd : exp (-D) = 1 / t ^ 2) :
    exp (-D) * (q * t + twins l ρ) ≤ 4 * (N / t) := by
  have hp : 0 < t := by linarith
  rw [hd, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  rw [show 4 * (N / t) * t ^ 2 = 4 * N * t by field_simp]
  linarith only [hs.twins_le, mul_le_mul_of_nonneg_right hq hp.le,
    mul_le_mul_of_nonneg_left ht hs.size.le]

theorem cap_small (hk : Large k) (hn : k ≤ n) :
    3 * (k : ℝ) ^ 2 * energyCap k n ≤ expectedUnforced k n := by
  have hk' := hk.kpos
  have hl := hk.lpos
  have ha := large_width hk
  have hb : (16 : ℝ) ≤ k := by exact_mod_cast ha
  have he : 24 * (k : ℝ) ^ 3 * log k ≤ (k : ℝ) ^ 60 := by
    have hc : 24 * log k ≤ (k : ℝ) ^ 3 := by
      have hm := log_le_self hk'.le
      have hh : 24 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        linarith only [mul_le_mul_of_nonneg_right
          (show (24 : ℝ) ≤ k ^ 2 by nlinarith only [hb]) hk'.le]
      linarith only [hm, hh]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg hk'.le 3)] :
      24 * (k : ℝ) ^ 3 * log k ≤ (k : ℝ) ^ 6) (pow_le_pow_right₀ (by linarith) (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))
    (le_trans ?_ (parameters_of_width ha hn).2)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

theorem cap_payment (hw : Window k n T δ) :
    (T + logTilt k n) * energyCap k n ≤ expectedUnforced k n / prefixRate k n := by
  have hp := prefix_pos hw.large hw.fits
  have ht : T ≤ prefixRate k n := by
    linarith only [hw.high, add_one_le_exp (2 * T), hw.test,
      log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hd : logTilt k n ≤ 2 * prefixRate k n :=
    mul_le_mul_of_nonneg_left (log_le_self hp.le) (by norm_num)
  have hh := pow_le_pow_left₀ hp.le (prefix_bounds hw.large hw.fits).2.2 2
  rw [le_div_iff₀ hp]
  have he : (T + logTilt k n) * prefixRate k n ≤ 3 * (k : ℝ) ^ 2 := by
    linarith only [hh, mul_le_mul_of_nonneg_right (add_le_add ht hd) hp.le]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (cap_small hw.large hw.fits)

theorem Window.odds_cost (hw : Window k n T δ) (hq : (q : ℝ) ≤ expectedUnforced k n) :
    2 * exp (-prefixRate k n) * q ≤ 2 * (expectedUnforced k n / prefixRate k n) := by
  have hp := prefix_pos hw.large hw.fits
  have hk : 1 ≤ (k : ℝ) := by linarith only [hw.large.hl, log_le_self hw.large.kpos.le]
  have he : exp (-prefixRate k n) * prefixRate k n ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (exp_pos _).le hk)
      hp.le) hw.rare
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [le_div_iff₀ hp, mul_right_comm]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) he).trans hq

theorem loss_bound (hw : Window k n T δ) (hs : Shape q l ρ (expectedUnforced k n) u)
    (hq : (q : ℝ) ≤ expectedUnforced k n) (κ : ℝ) :
    loss q l (energyCap k n) (prefixRate k n) ρ (expectedUnforced k n) T (logTilt k n) κ ≤
      (T * κ + 25 * exp (-T) + (overhead T + 7) / prefixRate k n) * expectedUnforced k n +
        (3 + log (3 * expectedUnforced k n)) := by
  have ht : 1 ≤ prefixRate k n := by
    linarith only [hw.large.hl, (prefix_bounds hw.large hw.fits).1]
  have ha := tilt_cost hs hq ht (logTilt_eq hw.large hw.fits)
  have he := log_le_log (Nat.cast_pos.mpr hs.columns) hs.cap
  unfold loss
  simp only [div_eq_mul_inv] at ha ⊢
  have hb := cap_payment hw
  have hc := hw.odds_cost hq
  simp only [div_eq_mul_inv] at hb hc
  linarith only [ha, hb, hc, he, hs.column_rate]

end

end

end Papers.arxiv_2611_05981.Witness
