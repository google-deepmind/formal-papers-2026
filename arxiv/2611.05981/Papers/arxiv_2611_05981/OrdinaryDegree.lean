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

public import Papers.arxiv_2611_05981.OrdinaryOdds

/-!
# Exponential moments of the ordinary Poisson degree
-/

namespace Papers.arxiv_2611_05981.Ordinary

public section

noncomputable section

open Finset Real Pinning TreeUpdate

variable {D z m : ℝ} {f : ℕ → ℝ}

/-- Probability of an ordinary degree, for real parameter `D ≥ 0`. -/
@[expose] def pois (D : ℝ) (N : ℕ) := exp (-D) * D ^ N / N.factorial

theorem pois_eq (hD : 0 ≤ D) (N : ℕ) :
    pois D N = (ProbabilityTheory.poissonMeasure ⟨D, hD⟩).real {N} :=
  (ProbabilityTheory.poissonMeasure_real_singleton ⟨D, hD⟩ N).symm

theorem pois_nonneg (hD : 0 ≤ D) (N : ℕ) : 0 ≤ pois D N := by unfold pois; positivity

theorem pois_power (D z : ℝ) :
    HasSum (fun N ↦ pois D N * z ^ N) (exp (D * (z - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (D * z)).mul_left (exp (-D)) using 1
  · funext N
    rw [pois, mul_pow]
    ring
  · rw [← exp_eq_exp_ℝ, ← exp_add]
    congr 1
    ring

theorem pois_total (D : ℝ) : HasSum (pois D) 1 := by simpa using pois_power D 1

theorem pois_shift (h : HasSum (fun N ↦ pois D N * f (N + 1)) m) :
    HasSum (fun N ↦ pois D N * (N * f N)) (D * m) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  refine (h.mul_left D).congr_fun fun N ↦ ?_
  rw [pois, pois, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
  field_simp

theorem pois_first (D z : ℝ) :
    HasSum (fun N ↦ pois D N * (N * z ^ N)) (D * z * exp (D * (z - 1))) := by
  rw [mul_assoc]
  refine pois_shift ?_
  refine ((pois_power D z).mul_left z).congr_fun fun N ↦ ?_
  rw [pow_succ]
  ring

theorem pois_mean (D : ℝ) : HasSum (fun N ↦ pois D N * N) D := by
  simpa using pois_first D 1

theorem pois_second (D z : ℝ) :
    HasSum (fun N ↦ pois D N * ((N : ℝ) ^ 2 * z ^ N))
      ((D * z + (D * z) ^ 2) * exp (D * (z - 1))) := by
  have ht : HasSum (fun N ↦ pois D N * ((N + 1 : ℕ) * z ^ (N + 1)))
      (z * (D * z * exp (D * (z - 1)) + exp (D * (z - 1)))) := by
    refine (((pois_first D z).add (pois_power D z)).mul_left z).congr_fun fun N ↦ ?_
    rw [pow_succ, Nat.cast_succ]
    ring
  convert pois_shift (f := fun N ↦ N * z ^ N) ht using 1
  · funext N
    ring
  · ring

/-- Expected coefficient at degree rate `D`. -/
@[expose] def meanCoeff (d : ℕ) (v D : ℝ) :=
  let L := D * exp (slack d)
  base d (1 / 2 - v) *
    (D + 24 * (1 / 3) ^ d * ((L + L ^ 2) * exp (D * (exp (slack d) - 1))))

theorem coeff_sum (D v : ℝ) (d : ℕ) :
    HasSum (fun N ↦ pois D N * coeff d v N) (meanCoeff d v D) := by
  refine (((pois_mean D).add ((pois_second D (exp (slack d))).mul_left
    (24 * (1 / 3) ^ d))).mul_left (base d (1 / 2 - v))).congr_fun fun N ↦ ?_
  rw [coeff, exp_nat_mul]
  ring

end

end

end Papers.arxiv_2611_05981.Ordinary
