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

public import Papers.arxiv_2611_05981.RepairBlockedMark
import Papers.arxiv_2611_05981.RepairLinkMoment
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting signed clauses without a valid root in Lemma 7.11(i)

The allowed signs contribute a weight two on avoided variables and at
most one elsewhere in the forbidden set. We bound the scope product by
sampling without replacement.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Augmentation

variable {n k : ℕ}

private def allowedSigns (B D : Finset (Fin n)) (i : Fin n) : ℝ :=
  (if i ∈ B then 2 else 0) + (if i ∈ D then 1 else 0)

private theorem allowedSigns_nonneg (B D : Finset (Fin n)) (i : Fin n) :
    0 ≤ allowedSigns B D i := by
  unfold allowedSigns
  split_ifs <;> norm_num

private theorem blocked_signs (z : Assignment n) (B D : Finset (Fin n)) (s : Scope n k) :
    (∑ a : ↥s.val → Bool, if blockedMark (k := k) z B D ⟨s, a⟩ then (1 : ℝ) else 0) ≤
      ∏ i ∈ s.val, allowedSigns B D i := by
  by_cases hs : s.val ⊆ B ∪ D
  · have hc := signs_inside_count z B s
    have hw (a : ↥s.val → Bool) :
        blockedMark (k := k) z B D ⟨s, a⟩ ↔ sat (drawClause (k := k) ⟨s, a⟩) z ⊆ B :=
      and_iff_left hs
    simp only [hw, sum_boole]
    refine le_trans (Nat.cast_le.mpr hc) ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, show B ∩ s.val = s.val.filter (· ∈ B) by
      ext; simp [and_comm], ← prod_const, prod_filter]
    refine prod_le_prod₀ (fun i _ ↦ by split <;> norm_num) ?_
    intro i hi
    have hor := mem_union.mp (hs hi)
    unfold allowedSigns
    rcases hor with h | h <;> simp [h] <;> split <;> norm_num
  · have ha (a : ↥s.val → Bool) : ¬ blockedMark (k := k) z B D ⟨s, a⟩ := fun h ↦ hs h.2
    simp only [ha, ite_false, sum_const_zero]
    exact prod_nonneg fun i _ ↦ allowedSigns_nonneg B D i

/-- Uniform bound for one signed clause, before exposing any of the
clauses forcing variables in the avoided set. -/
theorem blockedMark_mass_of_weight (hn : 0 < n) (hkn : k ≤ n) (z : Assignment n)
    (B D : Finset (Fin n)) {q : ℝ} (h : 2 * (B.card : ℝ) + D.card ≤ q * n) :
    (∑ c, if blockedMark z B D c then clauseWeight hkn c else 0) ≤ q ^ k / 2 ^ k := by
  have hw (c : RandomClause n k) : clauseWeight hkn c =
      (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  have ht (c : RandomClause n k) :
      (if blockedMark z B D c then clauseWeight hkn c else 0) =
        (if blockedMark z B D c then (1 : ℝ) else 0) / Fintype.card (RandomClause n k) := by
    split <;> simp [hw, one_div]
  simp only [ht, ← sum_div]
  rw [Fintype.sum_sigma]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun s _ ↦ blocked_signs z B D s)
    (by positivity : 0 ≤ (Fintype.card (RandomClause n k) : ℝ))).trans ?_
  rw [sum_coe_sort _ (fun s ↦ ∏ i ∈ s, allowedSigns B D i),
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_div]
  have ha := allowedSigns_nonneg B D
  refine div_le_div_of_nonneg_right ((samplingWithoutReplacement hn hkn _ ha).trans
    (pow_le_pow_left₀ (div_nonneg (sum_nonneg fun i _ ↦ ha i) (Nat.cast_nonneg n)) ?_ k))
    (by positivity)
  rw [div_le_iff₀ (by positivity)]
  unfold allowedSigns
  rw [sum_add_distrib, sum_ite_mem, sum_ite_mem]
  simp only [univ_inter, sum_const, nsmul_eq_mul, mul_one]
  linarith only [h]

/-- When at least half the variables are allowed roots, the normalized
scope weight is bounded by a fixed constant less than one. -/
theorem blockedMark_mass (hn : 0 < n) (hkn : k ≤ n) (z : Assignment n)
    (B D : Finset (Fin n)) (hb : (B.card : ℝ) ≤ (n : ℝ) / 20)
    (hd : (D.card : ℝ) ≤ (n : ℝ) / 2) :
    (∑ c, if blockedMark z B D c then clauseWeight hkn c else 0) ≤ (3 / 5) ^ k / 2 ^ k := by
  exact blockedMark_mass_of_weight hn hkn z B D (by linarith only [hb, hd])

/-- The allowed fraction of roots may also tend to zero with the width. -/
theorem thinMark_mass (hn : 0 < n) (hkn : k ≤ n) (z : Assignment n)
    (B D : Finset (Fin n)) (hb : (B.card : ℝ) ≤ Real.log k ^ 32 / (8 * k) * n)
    (hd : (D.card : ℝ) ≤ (1 - Real.log k ^ 32 / (2 * k)) * n) :
    (∑ c, if blockedMark z B D c then clauseWeight hkn c else 0) ≤
      Real.exp (-(Real.log k ^ 32) / (4 * k)) ^ k / 2 ^ k := by
  refine blockedMark_mass_of_weight hn hkn z B D ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Nat.cast_nonneg n))
  simp only [div_eq_mul_inv, mul_inv_rev] at hb hd ⊢
  linarith only [hb, hd]

end

end Papers.arxiv_2611_05981.LocalRepair
