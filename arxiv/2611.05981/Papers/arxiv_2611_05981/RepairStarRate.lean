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

public import Papers.arxiv_2611_05981.RepairStarMass
public import Papers.arxiv_2611_05981.EscapeUnforcedDensity
import Papers.arxiv_2611_05981.RepairForcingCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of a newly inserted forcing clause

Charge one unit for a forcing clause with too few possible leaves, and
a fraction of one unit for each forcing occurrence. The latter charges
sum to at least one at a root with too many forcing clauses.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Finset Augmentation Escape

variable {n k m : ℕ}

/-- Contribution of one occurrence when enough unforced variables remain. -/
@[expose] noncomputable def starCharge (z : Assignment n) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) : ℝ :=
  if ((forcedVars z S).card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n then
    ((if forcesIn z univ c then (1 : ℝ) / ⌊Real.log k ^ 6⌋₊ else 0) +
      if starMark z ⌊Real.log k ^ 6⌋₊ S c then 1 else 0)
  else 0

theorem starCharge_nonneg (z : Assignment n) (S : Multiset (RandomClause n k))
    (c : RandomClause n k) : 0 ≤ starCharge z S c := by
  unfold starCharge
  split_ifs <;> positivity

private theorem star_scalar {x : ℝ} (hx : 128 ≤ x) :
    x * (1 / (⌊x ^ 6⌋₊ : ℝ) + 2 ^ (⌊x ^ 6⌋₊ + 1) * Real.exp (-(x ^ 10) / 4)) ≤
      1 / 32 := by
  let s := ⌊x ^ 6⌋₊
  have h1 : 1 ≤ x := by linarith
  have hs : (s : ℝ) ≤ x ^ 6 := Nat.floor_le (by positivity)
  have hl : 64 * x ≤ (s : ℝ) := by
    have ha : x ^ 6 < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb : 128 * x ≤ x ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by positivity)
    linarith only [ha, hb, hx, pow_le_pow_right₀ h1 (show 2 ≤ 6 by decide)]
  have hp : 0 < (s : ℝ) := by linarith
  have h10 : 2 * s + 1 ≤ x ^ 10 / 4 := by
    have ha := mul_le_mul_of_nonneg_right hx (show 0 ≤ x ^ 6 by positivity)
    linarith only [ha, hs, hp, hl, hx, pow_le_pow_right₀ h1 (show 7 ≤ 10 by decide)]
  have he : 2 ^ (s + 1) * Real.exp (-(x ^ 10) / 4) ≤ 1 / (s : ℝ) := by
    calc
      _ ≤ Real.exp 1 ^ (s + 1) * Real.exp (-(x ^ 10) / 4) := by
        refine mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) ?_ _) (Real.exp_pos _).le
        linarith only [Real.add_one_le_exp 1]
      _ ≤ Real.exp (-(s : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
        exact Real.exp_monotone (by linarith only [h10])
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hp (by linarith only [Real.add_one_le_exp (s : ℝ)])
  refine (mul_le_mul_of_nonneg_left (add_le_add_right he _) (zero_le_one.trans h1)).trans ?_
  change x * (1 / (s : ℝ) + 1 / s) ≤ 1 / 32
  field_simp
  linarith only [hl]

private theorem star_charge_le (hk : 2 ≤ k) (hkn : k ≤ n) (z : Assignment n)
    (S : Multiset (RandomClause n k)) :
    (∑ c, clauseWeight hkn c * starCharge z ({c} + S) c) ≤
      (k : ℝ) / 2 ^ k * (1 / (⌊Real.log k ^ 6⌋₊ : ℝ) +
        2 ^ (⌊Real.log k ^ 6⌋₊ + 1) * Real.exp (-(Real.log k ^ 10) / 4)) := by
  let s := ⌊Real.log k ^ 6⌋₊
  by_cases hS : ((forcedVars z S).card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n
  · have hm := forcesIn_mass (by omega) hkn z univ
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [card_fin, mul_div_cancel_right₀ _ hn] at hm
    rw [mul_add]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
      (starMark_mass hk hkn z S s hS))
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro c _
    have hw := clauseWeight_pos hkn c
    unfold starCharge
    split
    · rw [mul_add]
      dsimp only [s]
      split_ifs <;> simp
    · rw [mul_zero]
      split_ifs <;> positivity
  · have hzero (c : RandomClause n k) : starCharge z ({c} + S) c = 0 := by
      have h := (forcedVars_stable z univ S c (subset_univ _)).1
      exact ite_eq_right (fun hc ↦ hS ((Nat.cast_le.mpr h).trans hc))
    simp only [hzero, mul_zero, sum_const_zero]
    positivity

/-- The expected charge of one inserted occurrence times the Poisson mean
is at most one thirty-second of the number of variables. -/
theorem eventual_star_rate :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ unforcedDensity k → ∀ (z : Assignment n) S,
      m * (∑ c, clauseWeight hkn c * starCharge z ({c} + S) c) ≤ (n : ℝ) / 32 := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 128]
    with k hk hl
  change 128 ≤ Real.log k at hl
  intro n hkn m hm z S
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ : (m : ℝ) * (k / 2 ^ k) ≤ (n : ℝ) * Real.log k := by
    have hlog : 0 ≤ Real.log (Real.log k) := Real.log_nonneg (by linarith)
    rw [unforcedDensity] at hm
    have h : (m : ℝ) / n ≤ 2 ^ k * Real.log k / k :=
      hm.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity)) hp.le)
    field_simp at h ⊢
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left (star_charge_le hk hkn z S) (Nat.cast_nonneg m)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hμ (by positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (star_scalar hl) hn.le).trans_eq (by ring)

end

end Papers.arxiv_2611_05981.LocalRepair
