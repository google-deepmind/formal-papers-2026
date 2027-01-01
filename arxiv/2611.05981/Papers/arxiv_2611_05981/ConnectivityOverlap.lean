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

public import Papers.arxiv_2611_05981.ConnectivityEndpoint
public import Papers.arxiv_2611_05981.OverlapFull
public import Papers.arxiv_2611_05981.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized overlap estimates at the endpoint of Theorem 1.1

Appendix A uses independent uniform assignments for overlap expectations
and random formulas for count moments. The weighted second moment connects
the two averages. To obtain the strict variance estimate, apply the
exponential bound with one more clause and use a diagonal pair.
-/

namespace Papers.arxiv_2611_05981

public section

noncomputable section

open Filter Finset

variable {n k m : ℕ}

namespace Weighted

/-- Expectation over two independent uniform assignments. -/
@[expose] def pairMean (f : Assignment n → Assignment n → ℝ) : ℝ :=
  (∑ x, ∑ y, f x y) / ((2 : ℝ) ^ n) ^ 2

/-- Equation (norm-overlap-identity) of Appendix A. The one-clause function
`deviation` is the hypergeometric sum in `deviation_average`. -/
theorem overlap_identity (hk : 16 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    (∑ d : FormulaDraw n k m, drawMass hkn d * total weight d ^ 2) /
      (∑ d : FormulaDraw n k m, drawMass hkn d * total weight d) ^ 2 =
        pairMean (fun x y ↦ (1 + deviation hkn x y) ^ m) := by
  have he (x y : Assignment n) :
      1 + deviation hkn x y = correlation weight hkn x y / center k ^ 2 := by
    rw [deviation, ite_eq_left hk, add_comm, sub_add_cancel]
  rw [mean_total_sq, mean_total weight hkn (weight_mean hkn), pairMean]
  simp only [he, div_pow, ← sum_div, div_div, mul_pow]
  ring

/-- Relative variance of the weighted count, extended by zero outside the
large-width range where `center_lower` guarantees a positive mean. -/
@[expose] def relativeVariance (hkn : k ≤ n) (m : ℕ) : ℝ :=
  if 16 ≤ k then
    (∑ d : FormulaDraw n k m, drawMass hkn d * (total weight d - 2 ^ n * center k ^ m) ^ 2) /
      (2 ^ n * center k ^ m) ^ 2
  else 0

/-- Subtracting the squared mean gives the overlap expression for the variance. -/
theorem relativeVariance_eq (hk : 16 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    relativeVariance hkn m = pairMean (fun x y ↦ (1 + deviation hkn x y) ^ m) - 1 := by
  have hc : 0 < center k := by linarith [center_lower hk]
  rw [relativeVariance, ite_eq_left hk, variance_eq weight hkn (weight_mean hkn),
    ← overlap_identity hk hkn, mean_total_sq, mean_total weight hkn (weight_mean hkn),
    sub_div, div_self (by positivity)]

/-- The exponential test bounds the relative variance before any density restriction. -/
theorem relativeVariance_le (hk : 16 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    relativeVariance hkn m ≤ pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) := by
  have h (x y : Assignment n) :
      (1 + deviation hkn x y) ^ m ≤ Real.exp (m * |deviation hkn x y|) := by
    have hn : 0 ≤ 1 + deviation hkn x y := by
      rw [deviation, ite_eq_left hk, add_comm, sub_add_cancel, correlation]
      exact div_nonneg (div_nonneg (sum_nonneg fun c _ ↦
        mul_nonneg (weight_nonneg x c) (weight_nonneg y c)) (by positivity)) (by positivity)
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ hn ?_ m
    rw [add_comm]
    exact (add_le_add_left (le_abs_self _) _).trans (Real.add_one_le_exp _)
  have he : (∑ _ : Assignment n, ∑ _ : Assignment n, (1 : ℝ)) = ((2 : ℝ) ^ n) ^ 2 := by
    simp [Assignment, sq]
  rw [relativeVariance_eq hk hkn, pairMean, pairMean]
  simp only [sum_sub_distrib, he, sub_div, div_self (by positivity : ((2 : ℝ) ^ n) ^ 2 ≠ 0)]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h x y) (by positivity)) _

private theorem diagonal_pos (hk : 16 ≤ k) (hkn : k ≤ n) (x : Assignment n) :
    0 < deviation hkn x x := by
  have hc : 0 < center k := by linarith [center_lower hk]
  rw [deviation, ite_eq_left hk, sub_pos, one_lt_div (by positivity), correlation]
  simp_rw [← sq (weight x _)]
  rw [weight_sq_mean hkn, mul_add, ← sq]
  exact lt_add_of_pos_right _ (by positivity)

/-- Strict version of the exponential overlap bound at any count for which
the next count also satisfies the non-strict estimate. -/
theorem pairMean_exp_lt (hk : 16 ≤ k) (hkn : k ≤ n) (ho : OverlapBound hkn (m + 1)) :
    pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) < 1 / (10 * (n : ℝ)) := by
  rw [pairMean, div_lt_iff₀ (by positivity), one_div, inv_mul_eq_div]
  refine lt_of_lt_of_le ?_ ho.2
  refine sum_lt_sum_of_nonempty univ_nonempty fun x _ ↦ ?_
  refine sum_lt_sum (fun y _ ↦ ?_) ⟨x, mem_univ _, ?_⟩
  · exact sub_le_sub_right (Real.exp_monotone (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ m)) (abs_nonneg _))) _
  · exact sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr (Nat.lt_succ_self m)) (abs_pos.mpr (diagonal_pos hk hkn x).ne'))) _

end Weighted

namespace Connectivity

open SoftField Weighted

/-- Weighted overlap, unweighted second moment, and solution count at every
density up to the full endpoint of Theorem 1.1, including zero clauses. -/
theorem eventual_endpoint_overlap :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ endpoint k →
      relativeVariance hkn m ≤ pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) ∧
      pairMean (fun x y ↦ Real.exp (m * |deviation hkn x y|) - 1) < 1 / (10 * (n : ℝ)) ∧
      (∑ d : FormulaDraw n k m, drawMass hkn d * ((drawSolutions d).card : ℝ) ^ 2) /
        (2 ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) ^ 2 ≤
          2 * Real.exp (2 * m * ((2 : ℝ) ^ k)⁻¹ * (2 / 3) ^ k) ∧
      1 - 1 / (2 * (n : ℝ)) ≤ ∑ d : FormulaDraw n k m with
        Real.exp ((n : ℝ) / (2 * Real.log k)) ≤ (drawSolutions d).card, drawMass hkn d := by
  classical
  filter_upwards [eventual_overlap, eventual_density gammaStar_bounds.2,
    solution_count_lower, eventually_ge_atTop 16] with k hov hd hz hk
  filter_upwards [hov, hz (fun _ ↦ 0) tendsto_const_nhds] with n ho hn
  obtain ⟨hkn, hcount⟩ := hn
  refine ⟨hkn, ?_⟩
  intro m hm
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hα : (m : ℝ) / n ≤ countDensity k := hm.trans hd.2.2
  refine ⟨relativeVariance_le hk hkn m, pairMean_exp_lt hk hkn (ho hkn _ ?_), ?_, ?_⟩
  · rw [Nat.cast_succ, add_div]
    exact add_le_add hα (div_le_one_of_le₀ hn1 (by positivity))
  · have hM := expectedCount_pos (n := n) (m := m) (show 0 < k by omega)
    rw [div_le_iff₀ (by positivity), mul_right_comm]
    exact secondMoment_le (by omega) hkn (hm.trans hd.1)
  · obtain ⟨hp, hlow⟩ := hcount m (by simpa using hα)
    refine hp.trans (sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ ↦ (drawMass_pos hkn d).le)
    intro d hd'
    refine mem_filter.mpr ⟨mem_univ _, hlow.trans ?_⟩
    exact (div_le_iff₀' (cutoffFactor_pos (by omega))).mpr (mem_filter.mp hd').2

end Connectivity

end

end

end Papers.arxiv_2611_05981
