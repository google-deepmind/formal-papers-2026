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

public import Papers.arxiv_2611_05981.ObstructionScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summing the weighted bound for obstructed trees
-/

namespace Papers.arxiv_2611_05981.Obstruction

public section

noncomputable section

open Finset Real

open LocalRepair

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}

theorem geometric {B C : ℝ} (hp : 0 ≤ B) (hc : 0 ≤ C) (hr : B * C ≤ 1 / 2) (t : ℕ) :
    ∑ r ∈ range (t + 1), B ^ (r + 1) * C ^ r ≤ B * 2 := by
  have hg : ∑ r ∈ range (t + 1), (1 / 2 : ℝ) ^ r ≤ 2 := by
    have he := geom_sum_mul (1 / 2 : ℝ) (t + 1)
    linarith only [he, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (t + 1) by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hp)
  rw [mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  rw [pow_succ', mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp hc) hr _) hp

theorem sum_estimate (h : Scale k) (hm : (m : ℝ) / n ≤ repairDensity k)
    (ht : 2 * tilt k * log k ≤ t) :
    ∑ r ∈ range (t + 1), countTerm n k m r (t - r) ≤ 2 / sqrt k ^ t := by
  have hf := forcingMean_mem h.toLarge hm
  have hp := zero_lt_one.trans_le h.tilt_bounds.1
  have hμ := hf.1
  have hs : 0 < sqrt k := sqrt_pos.mpr h.kpos
  have hg := geometric (by positivity) (by positivity) (h.ratio hf.2 hf.1) t
  have he := (h.norm hf.2).trans (exp_monotone ht)
  apply le_of_mul_le_mul_left _ (pow_pos hp t)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun r hr ↦ ?_) (hg.trans
    ((mul_le_mul_of_nonneg_right he (by norm_num)).trans_eq ?_))
  · have hr' := Nat.le_of_lt_succ (mem_range.mp hr)
    simpa only [Nat.add_sub_of_le hr'] using count_weighted hp.le n k m r (t - r)
  · rw [tilt, mul_pow, ← exp_nat_mul, mul_one]
    field_simp

/-- The good-set part of the lemma, for the ordinary law without a count cutoff. -/
theorem good_mass (h : Scale k) (hkn : k ≤ n) (hm : (m : ℝ) / n ≤ repairDensity k)
    (ht : 2 * tilt k * log k ≤ t)
    (hs : (t : ℝ) + 1 ≤ n / (16 * (k : ℝ) ^ (2 * ⌈log k ^ 6⌉₊))) (v : Fin n) :
    mass hkn (fun (d : FormulaDraw n k m) x ↦ PoissonSupport.Avoids k (drawFormula d) x ∧
      bad k t v (drawFormula d) x) ≤ 2 / sqrt k ^ t :=
  (sum_bound h.size hkn h.roots hs v).trans (sum_estimate h hm ht)

end

end

end Papers.arxiv_2611_05981.Obstruction
