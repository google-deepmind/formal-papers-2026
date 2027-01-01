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

public import Papers.arxiv_2611_05981.OverlapBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of signs sampled without replacement

The central-overlap bound in Appendix A starts from a recurrence obtained by
multiplying a sample product by one sign. A fresh index enlarges the set, while
a repeated index removes a factor because each sign squares to one.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset

variable {n k j : ℕ} {z : Fin n → ℝ}

private noncomputable def totalProd (z : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ A ∈ powersetCard j univ, ∏ i ∈ A, z i

/-- Choosing a fresh index is equivalent to marking a member of the enlarged set. -/
private theorem mark_fresh (j : ℕ) (f : Finset (Fin n) → Fin n → ℝ) :
    (∑ A ∈ powersetCard j univ, ∑ i ∈ Aᶜ, f A i) =
      ∑ B ∈ powersetCard (j + 1) univ, ∑ i ∈ B, f (B.erase i) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun ⟨A, i⟩ _ => ⟨insert i A, i⟩) (fun ⟨B, i⟩ _ => ⟨B.erase i, i⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    obtain ⟨hA, hi⟩ := mem_sigma.mp h
    have h' : i ∉ A := mem_compl.mp hi
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (card_insert_of_notMem h').trans (congrArg Nat.succ (mem_powersetCard.mp hA).2)⟩,
      mem_insert_self _ _⟩
  · rintro ⟨B, i⟩ h
    obtain ⟨hB, hi⟩ := mem_sigma.mp h
    have h' : i ∈ B := hi
    have hc : B.card = j + 1 := (mem_powersetCard.mp hB).2
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by simp only [card_erase_of_mem h', hc, Nat.add_sub_cancel]⟩,
      mem_compl.mpr (notMem_erase _ _)⟩
  · rintro ⟨A, i⟩ h
    have hi : i ∉ A := mem_compl.mp (mem_sigma.mp h).2
    simp only [erase_insert hi]
  · rintro ⟨B, i⟩ h
    have hi : i ∈ B := (mem_sigma.mp h).2
    simp only [insert_erase hi]
  · rintro ⟨A, i⟩ h
    have hi : i ∉ A := mem_compl.mp (mem_sigma.mp h).2
    simp only [erase_insert hi]

private theorem fresh_term (z : Fin n → ℝ) (j : ℕ) :
    (∑ A ∈ powersetCard j univ, ∑ i ∈ Aᶜ, z i * ∏ u ∈ A, z u) =
      ((j + 1 : ℕ) : ℝ) * totalProd z (j + 1) := by
  rw [mark_fresh, totalProd, mul_sum]
  refine sum_congr rfl fun B hB => ?_
  calc
    _ = ∑ _i ∈ B, ∏ u ∈ B, z u := sum_congr rfl fun i hi => mul_prod_erase B z hi
    _ = _ := by rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hB).2]

private theorem repeat_term (hz : ∀ i, |z i| = 1) (j : ℕ) :
    (∑ B ∈ powersetCard (j + 1) univ, ∑ i ∈ B, z i * ∏ u ∈ B, z u) =
      ((n - j : ℕ) : ℝ) * totalProd z j := by
  calc
    _ = ∑ B ∈ powersetCard (j + 1) univ, ∑ i ∈ B, ∏ u ∈ B.erase i, z u := by
      refine sum_congr rfl fun B _ => sum_congr rfl fun i hi => ?_
      rw [← mul_prod_erase B z hi, ← mul_assoc, ← sq, ← sq_abs, hz, one_pow, one_mul]
    _ = ∑ A ∈ powersetCard j univ, ∑ _i ∈ Aᶜ, ∏ u ∈ A, z u :=
      (mark_fresh j (fun A _ => ∏ u ∈ A, z u)).symm
    _ = _ := by
      rw [totalProd, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, (mem_powersetCard.mp hA).2]

private theorem total_recurrence (hz : ∀ i, |z i| = 1) (j : ℕ) :
    (∑ i, z i) * totalProd z (j + 1) =
      ((n - j : ℕ) : ℝ) * totalProd z j + ((j + 2 : ℕ) : ℝ) * totalProd z (j + 2) := by
  rw [← repeat_term hz j, ← fresh_term z (j + 1), ← sum_add_distrib, totalProd, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_mul, sum_add_sum_compl]

/-- Empty sample and singleton sample in Appendix A. -/
theorem averageProd_zero (z : Fin n → ℝ) : averageProd z 0 = 1 := by
  simp [averageProd, powersetCard_zero]

theorem averageProd_one (z : Fin n → ℝ) : averageProd z 1 = bias z := by
  simp [averageProd, bias, powersetCard_one, Nat.succ_le_iff]

private theorem total_normalize (z : Fin n → ℝ) (hj : j ≤ n) :
    totalProd z j = (n.choose j : ℝ) * averageProd z j := by
  have hpos : (0 : ℝ) < n.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [averageProd, ite_eq_left hj, mul_div_cancel₀ _ hpos.ne', totalProd]

private theorem choose_step (hj : j ≤ n) :
    (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = n.choose j * ((n : ℝ) - j) := by
  rw [← Nat.cast_sub hj]
  exact_mod_cast Nat.choose_succ_right_eq n j

/-- The three-term recurrence for the mean product under sampling without replacement. -/
theorem averageProd_recurrence (hz : ∀ i, |z i| = 1) (hj : 1 ≤ j) (hjn : j < n) :
    ((n : ℝ) - j) * averageProd z (j + 1) =
      n * bias z * averageProd z j - j * averageProd z (j - 1) := by
  obtain _ | j := j
  · omega
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hjn' : j + 1 ≤ n := hjn.le
  have hb : (∑ i, z i) = (n : ℝ) * bias z := by
    rw [bias, ite_eq_left (by omega), mul_div_cancel₀ _ hn.ne']
  have ht := total_recurrence hz j
  rw [hb, total_normalize z hjn', total_normalize z (show j ≤ n by omega),
    total_normalize z (show j + 2 ≤ n by omega), Nat.cast_sub (by omega)] at ht
  have h₁ := congrArg (fun x : ℝ => x * averageProd z j) (choose_step (show j ≤ n by omega))
  have h₂ := congrArg (fun x : ℝ => x * averageProd z (j + 2)) (choose_step hjn')
  have hc : (0 : ℝ) < n.choose (j + 1) := Nat.cast_pos.mpr (Nat.choose_pos hjn')
  apply mul_left_cancel₀ hc.ne'
  linarith! only [ht, h₁, h₂]

/-- The comparison parameter `t` of the central-overlap estimate is at most `3 / 4`. -/
theorem overlap_t_le (hk : 1 ≤ k) (hn : 32 * k ≤ n) (hR : |bias z| ≤ 1 / 2) :
    |bias z| + Real.sqrt (2 * (k : ℝ) / n) ≤ 3 / 4 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk : 32 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (2 * (k : ℝ) / n) ≤ 1 / 4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, (div_le_iff₀ hn').mpr (by linarith only [hnk])⟩
  linarith only [hR, hs]

private theorem quadratic_bound {N K J r s : ℝ} (hn : 0 ≤ N) (hj : 0 ≤ J) (hjk : J ≤ K)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hsq : N * s ^ 2 = 2 * K) (ht : r + s ≤ 3 / 4) :
    N * r * (r + s) + J ≤ (N - J) * (r + s) ^ 2 := by
  have ht' : (r + s) ^ 2 ≤ 1 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left ht' hj
  have h₂ := mul_nonneg hn (mul_nonneg hr hs)
  linarith only [h₁, h₂, hsq, hjk]

/-- Central-overlap bound on the hypergeometric products in Appendix A.
The induction uses the three-term recurrence, including its two initial values. -/
theorem averageProd_bound (hz : ∀ i, |z i| = 1) (hk : 1 ≤ k) (hn : 32 * k ≤ n)
    (hR : |bias z| ≤ 1 / 2) (hj : j ≤ k) :
    |averageProd z j| ≤ (|bias z| + Real.sqrt (2 * (k : ℝ) / n)) ^ j := by
  let s := Real.sqrt (2 * (k : ℝ) / n)
  let t := |bias z| + s
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := add_nonneg (abs_nonneg _) hs
  have hsquare : n * s ^ 2 = 2 * (k : ℝ) := by
    rw [show s ^ 2 = 2 * (k : ℝ) / n from Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ hn'.ne']
  change |averageProd z j| ≤ t ^ j
  induction j using Nat.twoStepInduction with
  | zero => simp [averageProd_zero]
  | one =>
    rw [averageProd_one, pow_one]
    exact le_add_of_nonneg_right hs
  | more j h₀ h₁ =>
    have hjk : j + 1 ≤ k := by omega
    have hjn : j + 1 < n := by omega
    have hpos : 0 < (n : ℝ) - (j + 1 : ℕ) := sub_pos.mpr (Nat.cast_lt.mpr hjn)
    have hrec := averageProd_recurrence hz (by omega) hjn
    rw [Nat.add_sub_cancel] at hrec
    have hquad : n * |bias z| * t + (j + 1 : ℕ) ≤ ((n : ℝ) - (j + 1 : ℕ)) * t ^ 2 :=
      quadratic_bound hn'.le (Nat.cast_nonneg _) (Nat.cast_le.mpr hjk) (abs_nonneg _) hs
        hsquare (overlap_t_le hk hn hR)
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_of_pos hpos, ← abs_mul, hrec, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_of_pos hpos]
    calc
      _ ≤ n * |bias z| * t ^ (j + 1) + (j + 1 : ℕ) * t ^ j := by
        exact add_le_add (mul_le_mul_of_nonneg_left (h₁ hjk) (by positivity))
          (mul_le_mul_of_nonneg_left (h₀ (by omega)) (by positivity))
      _ = (n * |bias z| * t + (j + 1 : ℕ)) * t ^ j := by ring
      _ ≤ (((n : ℝ) - (j + 1 : ℕ)) * t ^ 2) * t ^ j :=
        mul_le_mul_of_nonneg_right hquad (pow_nonneg ht _)
      _ = _ := by ring

end

end Papers.arxiv_2611_05981.Weighted
