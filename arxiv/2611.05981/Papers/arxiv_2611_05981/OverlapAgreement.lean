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

public import Papers.arxiv_2611_05981.OverlapIdentity
public import Papers.arxiv_2611_05981.Pair
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The agreement contribution outside the central overlap range

Sum all matching characters on a scope before removing the first four levels.
The full sum is supported on scopes contained in the agreement set. The bound
on the removed levels is uniform over the assignments and scopes.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset
open BooleanFunction (walshChar)

variable {n k : ℕ}

/-- The agreement set used in the unweighted pair estimate. -/
@[expose] noncomputable def agreements (x y : Assignment n) : Finset (Fin n) :=
  Papers.arxiv_2611_05981.agreement x y

@[simp] theorem mem_agreements {x y : Assignment n} {i : Fin n} :
    i ∈ agreements x y ↔ x i = y i := by
  simp [agreements, Papers.arxiv_2611_05981.agreement]

/-- The full matching character sum is a product of `1 + agreement x y i`. -/
theorem all_characters (s : Scope n k) (x y : Assignment n) :
    (∑ A : Finset ↥s.val,
      walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)) =
      if s.val ⊆ agreements x y then (2 : ℝ) ^ k else 0 := by
  simp_rw [walsh_mul_agreement]
  rw [← powerset_univ, ← prod_one_add]
  split
  next hs =>
    calc
      _ = ∏ _i : ↥s.val, (2 : ℝ) := by
        refine prod_congr rfl fun i _ ↦ ?_
        norm_num [agreement, mem_agreements.mp (hs i.property)]
      _ = _ := by
        rw [prod_const, card_univ, Fintype.card_coe, (mem_powersetCard.mp s.property).2]
  next hs =>
    obtain ⟨i, hi, hne⟩ := not_subset.mp hs
    apply prod_eq_zero (mem_univ (⟨i, hi⟩ : ↥s.val))
    simp [agreement, mt mem_agreements.mpr hne]

/-- In each fixed scope the deleted terms have total absolute mass `1 + low k`. -/
private theorem low_bound (s : Scope n k) (x y : Assignment n) :
    |∑ A ∈ (high s)ᶜ, walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)| ≤
      1 + (low k : ℝ) := by
  have hc : (high s)ᶜ.card = 1 + low k := by
    have he := card_add_card_compl (high s)
    rw [Fintype.card_finset, Fintype.card_coe, (mem_powersetCard.mp s.property).2] at he
    exact Nat.add_left_cancel (he.trans (card_high s).symm)
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, BooleanFunction.abs_walshChar, sum_const, nsmul_eq_mul, hc,
    Nat.cast_add, Nat.cast_one, mul_one]

private theorem high_bound (s : Scope n k) (x y : Assignment n) :
    |∑ A ∈ high s, walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)| ≤
      (if s.val ⊆ agreements x y then (2 : ℝ) ^ k else 0) + (1 + low k) := by
  let f (A : Finset ↥s.val) := walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)
  have he : (∑ A ∈ high s, f A) =
      (if s.val ⊆ agreements x y then (2 : ℝ) ^ k else 0) - ∑ A ∈ (high s)ᶜ, f A := by
    rw [eq_sub_iff_add_eq, sum_add_sum_compl]
    exact all_characters s x y
  change |∑ A ∈ high s, f A| ≤ _
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ?_ (low_bound s x y))
  exact (abs_of_nonneg (ite_nonneg (by positivity) le_rfl)).le

private theorem all_scope_sum (k : ℕ) (x y : Assignment n) :
    (∑ s : Scope n k, if s.val ⊆ agreements x y then (2 : ℝ) ^ k else 0) =
      ((agreements x y).card.choose k : ℝ) * 2 ^ k := by
  have hs : (powersetCard k univ).filter (· ⊆ agreements x y) =
      powersetCard k (agreements x y) := by
    ext
    simp [mem_powersetCard, and_comm]
  rw [sum_coe_sort _ (fun A ↦ if A ⊆ agreements x y then (2 : ℝ) ^ k else 0),
    ← sum_filter, hs, sum_const, nsmul_eq_mul, card_powersetCard]

/-- Appendix A. The full contribution is bounded by sampling with replacement.
The discarded low degrees contribute additively. -/
theorem deviation_agreements (hk : 16 ≤ k) (hkn : k ≤ n) (x y : Assignment n) :
    |deviation hkn x y| ≤ (((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2) *
      (((agreements x y).card / (n : ℝ)) ^ k * 2 ^ k + (1 + low k)) := by
  have hn : 0 < n := by omega
  have hp : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  rw [deviation_eq hk hkn, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ ((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2), abs_div, abs_of_pos hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := sum_le_sum (s := (univ : Finset (Scope n k))) fun s _ ↦ high_bound s x y
  rw [sum_add_distrib, all_scope_sum, sum_const, card_univ, card_scope, nsmul_eq_mul] at hu
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans hu) hp.le).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ hp.ne', ← div_mul_eq_mul_div]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (scopeInAgreementSet hn hkn (agreements x y)) (by positivity)) _

private theorem agreement_power (hk : 16 ≤ k) (hkn : k ≤ n) {a : ℝ}
    (ha : 0 ≤ a) (hd : a ≤ (1 - 8 / (k : ℝ)) * n) :
    (a / n) ^ k ≤ 1 / 256 := by
  have hn : 0 < n := by omega
  have hratio : a / n ≤ 1 - 8 / (k : ℝ) := (div_le_iff₀ (by positivity)).mpr hd
  have hbase : 1 - 8 / (k : ℝ) ≤ Real.exp (-8 / k) := by
    rw [sub_eq_add_neg, ← neg_div, add_comm]
    exact Real.add_one_le_exp _
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he' : (256 : ℝ) ≤ Real.exp 8 := by
    have hp := pow_le_pow_left₀ (by norm_num) he 8
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  calc
    _ ≤ Real.exp (-8 / k) ^ k := pow_le_pow_left₀ (by positivity) (hratio.trans hbase) _
    _ = Real.exp (-8) := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he'

/-- Away from nearly identical assignment pairs, the all-positive scopes and
the omitted low-degree characters each cost at most `2^k / 256`. -/
theorem deviation_away (hk : 16 ≤ k) (hkn : k ≤ n) (x y : Assignment n)
    (hd : ((agreements x y).card : ℝ) ≤ (1 - 8 / (k : ℝ)) * n)
    (hlow : 1 + (low k : ℝ) ≤ (2 : ℝ) ^ k / 256) :
    |deviation hkn x y| ≤ ((2 : ℝ) ^ k)⁻¹ / 32 := by
  have hp := agreement_power hk hkn (by positivity) hd
  have hc : 1 / 4 ≤ center k ^ 2 := by nlinarith [center_lower hk]
  refine (deviation_agreements hk hkn x y).trans ?_
  calc
    _ ≤ (((2 : ℝ) ^ k)⁻¹ ^ 2 / center k ^ 2) * (2 ^ k / 128) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hp (show (0 : ℝ) ≤ 2 ^ k by positivity)]
    _ ≤ (((2 : ℝ) ^ k)⁻¹ ^ 2 / (1 / 4)) * (2 ^ k / 128) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by norm_num) hc) (by positivity)
    _ = _ := by field_simp; norm_num

end

end Papers.arxiv_2611_05981.Weighted
