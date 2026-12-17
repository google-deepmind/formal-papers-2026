module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorLow
public import Papers.arxiv_2610_40510.ColorLogBound
public import Papers.arxiv_2610_40510.ColorProductMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging large correlations to the edge contribution

When there is an exceptional entry, the edge entropy has a fixed positive
lower bound from the row spread. When the log likelihood typically exceeds
the normalization, use instead the quartic deficit in the other edge estimate.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Real Finset
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ} {a : Fin q}

/-- Cost of a row with at least one large entry. -/
@[expose] noncomputable def highCost (ν : Law q) (t : ℝ) (a : Fin q) : Test q :=
  (6 + max 0 (center ν t a - L q) + tau * t) • W a +
    (1 / (4 * tau * t)) • centered ν t a + ∑ b ∈ high ν a, W b

lemma high_cost (h : Regime q t) (hν : Balanced ν) (a : Fin q) :
    avg ν (rate q t) (highCost ν t a) ≤ max 0 (center ν t a - L q) + 2 * tau * t := by
  simp only [highCost, map_add, map_smul, map_sum, smul_eq_mul, W_mean h.two hν, mul_one,
    sum_const, nsmul_eq_mul]
  have ht := h.pos
  have htau := tau_pos
  have h1 : (1 / (4 * tau * t)) * avg ν (rate q t) (centered ν t a) ≤ 4 / tau := by
    refine (mul_le_mul_of_nonneg_left (W_variance h.two ht hν a) (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have h2 : (#(high ν a) : ℝ) ≤ 32 := by exact_mod_cast card_high hν a
  linarith [h.large_deviation]

private lemma exceptional_edge (h : Regime q t) (hν : Balanced ν) (ha : a ∈ weak ν)
    (he : (high ν a).Nonempty) :
    max 0 (center ν t a - L q) + 3 * tau * t ≤ t * edge ν a := by
  rw [← max_add_add_right, zero_add]
  apply max_le
  · have h1 : 3 * tau ≤ edge ν a := by
      rw [tau]
      linarith [high_spread he, edge_ge_spread h.two hν a]
    linarith [mul_le_mul_of_nonneg_left h1 h.pos.le]
  · have h1 : 3 * tau ≤ z ν a ^ 4 / 2 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 64) (mem_weak.mp ha).le 4
      rw [tau]
      linarith
    rw [center]
    linarith only [mul_le_mul_of_nonneg_left h1 h.pos.le, h.gap',
      mul_le_mul_of_nonneg_left (edge_ge_theta h.two hν a) h.pos.le]

/-- Add the exceptional entry bound only for rows which need it. -/
@[expose] noncomputable def weakCost (ν : Law q) (t : ℝ) (a : Fin q) : Test q :=
  lowCost ν a + if (high ν a).Nonempty then highCost ν t a else 0

lemma weak_cost (h : Regime q t) (hν : Balanced ν) (ha : a ∈ weak ν) :
    avg ν (rate q t) (weakCost ν t a) ≤
      t * edge ν a - allowance #(weak ν) * (#(strong ν) / (q : ℝ)) := by
  have h1 := low_cost h hν a
  have htau := tau_pos
  have ht := h.pos
  rw [weakCost, map_add]
  split
  · rename_i he
    have h2 := mul_le_mul_of_nonneg_left (spread_bounds hν a).2 (mul_pos htau ht).le
    linarith only [h1, h2, high_cost h hν a, exceptional_edge h hν ha he]
  · rw [map_zero]
    have he := mul_le_mul_of_nonneg_left (edge_ge_spread h.two hν a) ht.le
    have h2 := mul_le_mul_of_nonneg_right (show tau ≤ 1 / 2 by norm_num [tau])
      (mul_nonneg ht.le (spread_bounds hν a).1)
    linarith only [h1, h2, he]

end Papers.arxiv_2610_40510.ColorEntropy
