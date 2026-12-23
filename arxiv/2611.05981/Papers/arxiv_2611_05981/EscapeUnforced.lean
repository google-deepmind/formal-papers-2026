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

public import Papers.arxiv_2611_05981.EscapeUnforcedDensity
public import Papers.arxiv_2611_05981.EscapeWitnessKernel
public import Papers.arxiv_2611_05981.EscapeIsolatedMass
public import Papers.arxiv_2611_05981.RepairBlockedMark
public import Papers.arxiv_2611_05981.RepairForcingCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Escape and unforced-root counts near the leading density

At density at most `2^k (log k - 10 log log k) / k`, each variable is
unforced with probability at least `(log k)^10 / k`. This supplies both
the expected flow for the single-flip kernel and a simultaneous supply
of candidate leaves for the repair trees.
-/

namespace Papers.arxiv_2611_05981.Escape

public section

open Finset Filter Augmentation Connectivity LocalRepair

variable {n k m : ℕ}

theorem total_unforced (z : Assignment n) (S : Multiset (RandomClause n k)) :
    total unforcedScore z S = (n : ℝ) - (forcedVars z S).card := by
  have he (i : Fin n) :
      (∃ c ∈ alive S z, Forces (drawClause c) z i) ↔ i ∈ forcedVars z S := by
    rw [mem_forcedVars]
    constructor
    · rintro ⟨c, hc, hf⟩
      exact ⟨c, (Multiset.mem_filter.mp hc).1, hf⟩
    · rintro ⟨c, hc, hf⟩
      exact ⟨c, Multiset.mem_filter.mpr ⟨hc, hf.symm ▸ singleton_nonempty i⟩, hf⟩
  have hs : (∑ i, if i ∈ forcedVars z S then (1 : ℝ) else 0) = (forcedVars z S).card := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [eq_sub_iff_add_eq, ← hs, total, ← sum_add_distrib]
  have h1 (i : Fin n) : unforcedScore (alive S z) z i +
      (if i ∈ forcedVars z S then (1 : ℝ) else 0) = 1 := by
    unfold unforcedScore
    simp only [he]
    split <;> simp
  simp only [h1, sum_const, card_fin, nsmul_eq_mul, mul_one]

theorem forceMass_le (hk : 1 ≤ k) (hkn : k ≤ n) (z : Assignment n) (i : Fin n) :
    forceMass hkn z i ≤ (k : ℝ) / n / 2 ^ k := by
  simpa [forcesIn, forceMass] using forcesIn_mass hk hkn z {i}

theorem unforced_lower (hk : 2 ≤ k) (hl : 1 ≤ Real.log k) (hkn : k ≤ n)
    (hm : (m : ℝ) / n ≤ unforcedDensity k) (z : Assignment n) :
    Real.log k ^ 10 / k * n ≤ poissonMass (clauseWeight hkn) (total unforcedScore z) m := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : m * ((k : ℝ) / n / 2 ^ k) ≤ Real.log k - 10 * Real.log (Real.log k) := by
    rw [unforcedDensity] at hm
    field_simp at hm ⊢
    linarith only [hm]
  have he : Real.log k ^ 10 / k =
      Real.exp (-(Real.log k - 10 * Real.log (Real.log k))) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hp, ← Real.exp_log (pow_pos (zero_lt_one.trans_le hl)
      10), Real.log_pow, Nat.cast_ofNat]
  rw [unforced_mass]
  calc
    _ = ∑ _i : Fin n, Real.log k ^ 10 / k := by
      rw [sum_const, card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [he, neg_mul]
      have hi := mul_le_mul_of_nonneg_left (forceMass_le (by omega) hkn z i) (Nat.cast_nonneg m)
      exact Real.exp_monotone (neg_le_neg (hi.trans hh))

/-- A legal single-coordinate move supplies the local flow throughout the
unforced-root density range. -/
theorem eventual_unforced_flow :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (hkn : k ≤ n) (m D : ℕ), (m : ℝ) / n ≤ unforcedDensity k →
      FlowInput hkn m D := by
  filter_upwards [eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with k hk hl
  change 1 ≤ Real.log k at hl
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  intro n hkn m D hm
  obtain ⟨K, hu, hd⟩ := unforced_updates (n := n) (k := k) D
  refine ⟨K, 1, unforcedScore, hu,
    Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hl) 6), unforced_marked, hd, fun z ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)).trans (unforced_lower hk hl hkn hm z)
  rw [treeTolerance, ite_eq_left hk]
  field_simp
  linarith only [pow_nonneg (zero_le_one.trans hl) 10]

/-- Except with exponentially small probability, at least half the lower
bound for the expected number of unforced roots is attained. -/
theorem eventual_unforced_tail :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ unforcedDensity k → ∀ z, poissonMass (clauseWeight hkn)
        (fun S ↦ if (1 - Real.log k ^ 10 / (2 * k)) * n < (forcedVars z S).card
          then 1 else 0) m ≤ Real.exp (-10 * repairScale k ^ 8 * n) := by
  filter_upwards [eventual_score_tail_at, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
      with k ht hk hl
  change 2 ≤ Real.log k at hl
  have h1 : 1 ≤ Real.log k := by linarith
  have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  filter_upwards [ht] with n hn
  intro hkn m hm z
  let b := Real.log k ^ 10 / (2 * k) * n
  have hb : b + 1 / (k : ℝ) * n ≤ Real.log k ^ 10 / k * n := by
    unfold b
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
    field_simp
    linarith only [hl, le_self_pow₀ h1 (by decide : 10 ≠ 0)]
  have hs := hn hkn m (unforced_size hk h1 hkn hm) 1
    (Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le h1) 6)) unforcedScore unforced_marked z b
    (hb.trans (unforced_lower hk h1 hkn hm z))
  have he (S : Multiset (RandomClause n k)) : total unforcedScore z S < b ↔
      (1 - Real.log k ^ 10 / (2 * k)) * n < (forcedVars z S).card := by
    rw [total_unforced, sub_mul, one_mul]
    exact sub_lt_comm
  simpa only [he] using hs

end

end Papers.arxiv_2611_05981.Escape
