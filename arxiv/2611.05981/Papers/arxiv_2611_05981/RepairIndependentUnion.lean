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

public import Papers.arxiv_2611_05981.RepairIndependentBlocked

/-!
# Simultaneous blocked-clause estimate for the two samples
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

open Escape

theorem eventual_blocked :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (h : k ≤ n) (m : ℕ), m + m ≤ 2 ^ k * n →
      ∀ z, cost h m (blocked (repairScale k) z) ≤ Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventual_blocked_rate, eventually_ge_atTop 20] with k hrate hk
  intro n h m hm z
  have hn : 0 < n := by omega
  have h₂ : 2 ≤ k := by omega
  let U := (univ : Finset (Fin n)).powerset.filter fun B ↦ (B.card : ℝ) ≤ repairScale k * n
  let t (B : Finset (Fin n)) :=
    max (repairScale k ^ 4 * n) (B.card / (1024 * Real.log k ^ 20))
  let E (B : Finset (Fin n)) (S : Multiset (Tagged n k)) :=
    ((unavailable z B (first S)).card : ℝ) ≤ (n : ℝ) / 2 ∧
      ⌈t B⌉₊ ≤ S.countP (mark z B S)
  classical
  rw [cost_eq]
  refine (poisson_union (prob_pos h) (prob_total h) (m + m) U E
    (blocked (repairScale k) z) ?_).trans ?_
  · rintro S ⟨B, hb, ha, hv⟩
    rw [plain, Multiset.countP_map, ← Multiset.countP_eq_card_filter] at hv
    exact ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ B), hb⟩, ha, Nat.ceil_le.mpr hv⟩
  refine (sum_le_sum (g := fun B : Finset (Fin n) ↦
    Real.exp (-11 * (repairScale k ^ 4 * n)) * (repairScale k ^ 4) ^ B.card) ?_).trans
      (le_trans ?_ (repair_sum_sets h₂ n))
  · intro B hB
    have hs : repairScale k ≤ 1 / 20 := (repairScale_bounds h₂).2.1.trans
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
    have hb : (B.card : ℝ) ≤ (n : ℝ) / 20 := by
      linarith only [(mem_filter.mp hB).2, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)]
    rw [← cost_eq h m (E B)]
    exact (marked_tail h hn m hb ⌈t B⌉₊).trans
      (hrate n (m + m) B.card ⌈t B⌉₊ hn hm (Nat.le_ceil (t B)))
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
