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

public import Papers.arxiv_2611_05981.ObstructionTransfer
public import Papers.arxiv_2611_05981.RepairDistanceRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The exceptional mass has enough exponential slack for the solution-count cutoff
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open Connectivity LocalRepair Filter

variable {k n m : ℕ}

/-- The residual error after transferring the set-avoidance event. -/
@[expose] def loss (n k : ℕ) := (n : ℝ) / (k : ℝ) ^ (9 * ⌈log k ^ 6⌉₊)

theorem margin (h : Scale k) (n : ℕ) :
    10 * repairScale k ^ 8 * n + loss n k ≤ 4 * PoissonSupport.price n k := by
  have hk : (32 : ℝ) ≤ k := by exact_mod_cast h.size
  have h1 : (1 : ℝ) ≤ k := by linarith only [hk]
  have hp := h.kpos
  let s := ⌈log k ^ 6⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (pow_pos h.lpos 6)
  have ha : 10 * repairScale k ^ 8 ≤ 1 / (k : ℝ) ^ (9 * s) := by
    rw [repairScale, ite_eq_left h.hk, inv_pow, ← pow_mul, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ k by linarith only [hk])
      (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (show 9 * s + 1 ≤ 100 * s * 8 by omega)
  have hb : 1 / (k : ℝ) ^ (9 * s) ≤ 1 / (32 * (k : ℝ) ^ (8 * s)) := by
    refine one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_)
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1 (by omega)
  change 10 * repairScale k ^ 8 * n + n / (k : ℝ) ^ (9 * s) ≤
    4 * ((n : ℝ) / (32 * (k : ℝ) ^ (8 * s)))
  have he := mul_le_mul_of_nonneg_right (ha.trans hb) (Nat.cast_nonneg (α := ℝ) n)
  have hf := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)
  have hg : 0 ≤ (n : ℝ) / (32 * (k : ℝ) ^ (8 * s)) := by positivity
  simp only [div_mul_eq_mul_div, one_mul] at he hf
  linarith only [he, hf, hg]

theorem eventual_exceptional :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ), 1 ≤ m →
      (m : ℝ) / n ≤ repairDensity k →
      cutMass h (fun (d : FormulaDraw n k m) x ↦ ¬PoissonSupport.Avoids k (drawFormula d) x) ≤
        exp (-loss n k) := by
  filter_upwards [eventual_scale, PoissonSupport.eventual_integer, eventual_distance_rate]
    with k hk hb hr
  filter_upwards [hb, hr, eventually_gt_atTop 0] with n hb' hr' hn
  intro h m hm hd
  have hc := hr' m (capacity hk.toLarge hn hd)
  have hp := (repairScale_bounds hk.hk).1
  have hu : exp (-(repairScale k ^ 8 / 2) * n) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  let C := 15 * sqrt m * exp (4 * m * ((2 : ℝ) ^ k)⁻¹ ^ 2)
  have hc' : 0 ≤ C := by unfold C; positivity
  have he : exp (-(4 * PoissonSupport.price n k)) ≤
      4 * exp (-10 * repairScale k ^ 8 * n) * exp (-loss n k) := by
    rw [mul_assoc, ← exp_add]
    refine le_trans (exp_monotone ?_) (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    linarith only [margin hk n]
  refine (exceptional hk.hk h hm (hb' h m hd)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc')
    (cutoffFactor_pos hn).le) ?_
  rw [← mul_assoc, mul_right_comm _ (exp (-loss n k))]
  exact mul_le_of_le_one_left (exp_pos _).le (hc.trans hu)

end

end

end Papers.arxiv_2611_05981.Obstruction
