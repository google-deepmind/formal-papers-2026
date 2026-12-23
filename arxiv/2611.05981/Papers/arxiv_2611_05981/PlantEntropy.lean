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

public import Papers.arxiv_2611_05981.PlantAvoid

/-!
# Summing expansion failures over possible disagreement sets
-/

namespace Papers.arxiv_2611_05981.Planted

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}

theorem choices_cost (hk : Large k) (ha : radius k n ≤ s) :
    (n.choose s : ℝ) * 2 ^ s ≤ exp (s * (log k / 8)) := by
  have hl := hk.lpos
  have hb := Obstruction.choose_exp n s (show 0 ≤ 1 / log k ^ 2 by positivity)
  rw [← div_eq_mul_one_div] at hb
  have he : (n.choose s : ℝ) * (1 / log k ^ 2) ^ s ≤ exp s :=
    hb.trans (exp_le_exp.mpr ha)
  have hh := mul_le_mul_of_nonneg_right he
    (show 0 ≤ exp (s * (log 2 + 2 * log (log k))) by positivity)
  have hx : 1 / log k ^ 2 * exp (log 2 + 2 * log (log k)) = 2 := by
    rw [exp_add, two_mul (log (log k)), exp_add, exp_log (by norm_num), exp_log hl]
    field_simp
  rw [← exp_add, exp_nat_mul, mul_assoc, ← mul_pow, hx] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  have hq : 1 + (log 2 + 2 * log (log k)) ≤ log k / 8 := by
    linarith only [hk.hbl, hk.hl, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg s)]

theorem choose_decay (hk : Large k) (hn : k ≤ n) (ha : radius k n ≤ s) :
    (n.choose s : ℝ) * (2 ^ s * exp (-(3 * Witness.prefixRate k n * s / 8))) ≤
      exp (-(1 / (4 * log k)) * n) := by
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (choices_cost hk ha) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hl := hk.lpos
  have he := mul_le_mul_of_nonneg_left ha hl.le
  rw [radius, show log k * ((n : ℝ) / log k ^ 2) = (1 / log k) * n by field_simp] at he
  have hp := mul_le_mul_of_nonneg_right (Witness.prefix_bounds hk hn).1 (Nat.cast_nonneg s)
  rw [show 1 / (4 * log k) = 1 / log k / 4 by ring]
  linarith only [he, hp]

/-- Expansion fails at a set of the indicated size. -/
@[expose] def missing (x : Assignment n) (N : ℝ) (s : ℕ) (d : FormulaDraw n k m) :=
  radius k n ≤ s ∧ ∃ A ∈ powersetCard s univ, ((reached x A d).card : ℝ) < N

theorem size_bound (hk : Large k) (hn : k ≤ n) (x : Assignment n) (hk' : 0 < k) (s : ℕ) :
    (law hk' hn x (prefixCount k n)).pr (missing x (expectedUnforced k n) s) ≤
      exp (-(1 / (4 * log k)) * n) := by
  let p := law hk' hn x (prefixCount k n)
  by_cases ha : radius k n ≤ s
  · refine (p.cover (powersetCard s univ)
      (fun A d ↦ ((reached x A d).card : ℝ) < expectedUnforced k n)
      (fun _ he ↦ he.2)).trans ?_
    have hb (A : Finset (Fin n)) (hA : A ∈ powersetCard s univ) :
        p.pr (fun d ↦ ((reached x A d).card : ℝ) < expectedUnforced k n) ≤
          2 ^ s * exp (-(3 * Witness.prefixRate k n * s / 8)) := by
      rw [← (mem_powersetCard.mp hA).2] at ha ⊢
      exact fixed_set hk hn x hk' ha
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul, card_powersetCard, card_fin]
    exact choose_decay hk hn ha
  · exact le_trans (le_of_eq (p.zero (fun _ h ↦ ha h.1))) (exp_pos _).le

end

end

end Papers.arxiv_2611_05981.Planted
