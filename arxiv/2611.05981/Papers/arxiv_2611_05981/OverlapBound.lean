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

public import Papers.arxiv_2611_05981.OverlapPairs
public import Papers.arxiv_2611_05981.OverlapMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exponential overlap bound at the densities of Theorem 1.1

The pair sum is estimated for each first endpoint separately. A small set of
second endpoints can be reserved for a direct estimate. At the densities of
Theorem 1.1 the exceptional set can be empty.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset Filter

variable {n k m : ℕ}

private theorem row_envelope (hn : 0 < n) (x : Assignment n) (S : Finset (Assignment n)) :
    (∑ y ∈ S, 1 / (2000 * n) * Real.exp (energy x y / 4)) ≤
      (2 : ℝ) ^ n / (20 * n) := by
  rw [← mul_sum]
  have h : (∑ y ∈ S, Real.exp (energy x y / 4)) ≤ (2 : ℝ) ^ n * 100 := by
    refine le_trans ?_ (square_moment hn x)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2000 * (n : ℝ)))).trans_eq ?_
  field_simp
  ring

/-- Separate any exceptional pairs from the range handled by the exponential
square moment. The exceptional set may depend on the first endpoint. -/
theorem overlap_of_rows (hk : 16 ≤ k) (hkn : k ≤ n) (hn : 32 * k ≤ n)
    (hn' : 4096000 ≤ n) (ha : centralScale k ≤ 1 / 1000000)
    (hm : (m : ℝ) ≤ 2 ^ k * (n : ℝ)) (S : Assignment n → Finset (Assignment n))
    (hs : ∀ x, (∑ y ∈ S x, Real.exp (m * |deviation hkn x y|)) ≤ (2 : ℝ) ^ n / (20 * n))
    (hf : ∀ x y, y ∉ S x → 1 / 2 < |bias (agreement x y)| →
      (m : ℝ) * |deviation hkn x y| ≤ n / 32) : OverlapBound hkn m := by
  have hn0 : 0 < n := by omega
  have hr (x : Assignment n) :
      (∑ y, (Real.exp (m * |deviation hkn x y|) - 1)) ≤ (2 : ℝ) ^ n / (10 * n) := by
    rw [← sum_add_sum_compl (S x)]
    have h1 := (sum_le_sum (s := S x) fun y _ ↦
      sub_le_self (Real.exp (m * |deviation hkn x y|)) zero_le_one).trans (hs x)
    have h2 := (sum_le_sum (s := (S x)ᶜ) fun y hy ↦
      pair_exp_le hk hkn hn hn' ha hm x y (hf x y (mem_compl.mp hy))).trans
        (row_envelope hn0 x _)
    refine (add_le_add h1 h2).trans_eq ?_
    field_simp
    ring
  refine ⟨hn0, (sum_le_sum fun x _ ↦ hr x).trans_eq ?_⟩
  simp only [sum_const, card_univ, nsmul_eq_mul, Assignment, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, sq]


/-- Direct bound for the densities used in the connectivity transfer,
without a separate estimate on pairs close in Hamming distance. -/
theorem connectivity_overlap (hk : 16 ≤ k) (hkn : k ≤ n) (hn : 32 * k ≤ n)
    (hn' : 4096000 ≤ n) (ha : centralScale k ≤ 1 / 1000000)
    (hα : (m : ℝ) / n ≤ 2 ^ k / 512) : OverlapBound hkn m := by
  have hn0 : 0 < n := by omega
  have hm := (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp hα
  refine overlap_of_rows hk hkn hn hn' ha ?_ (fun _ ↦ ∅) ?_
    (fun x y _ _ ↦ connectivity_exponent hk hkn hα x y)
  · linarith only [hm, Nat.cast_nonneg (α := ℝ) m]
  · intro x
    rw [sum_empty]
    positivity

end

end Papers.arxiv_2611_05981.Weighted
