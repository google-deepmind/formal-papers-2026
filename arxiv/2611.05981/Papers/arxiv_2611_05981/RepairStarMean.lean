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

public import Papers.arxiv_2611_05981.RepairStarCharge
public import Papers.arxiv_2611_05981.EscapeUnforced
public import Papers.arxiv_2611_05981.RepairStarLoss
public import Papers.arxiv_2611_05981.RepairStarRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Depth-one forcing trees at most roots of the finite draw
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation Escape Connectivity

open scoped Classical in
private def lost (z : Assignment n) (S : Multiset (RandomClause n k)) : ℝ :=
  if ((forcedVars z S).card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n then
    ∑ v, if treeExists 1 z v S then (0 : ℝ) else 1
  else 0

private def rare (z : Assignment n) (S : Multiset (RandomClause n k)) : ℝ :=
  if (1 - Real.log k ^ 10 / (2 * k)) * n < ((forcedVars z S).card : ℝ) then 1 else 0

private theorem total_mem {g : Fin n → ℝ} (hg : ∀ v, g v ∈ Set.Icc (0 : ℝ) 1) :
    (∑ v, g v) ∈ Set.Icc (0 : ℝ) n :=
  ⟨sum_nonneg fun i _ ↦ (hg i).1, (sum_le_sum fun i _ ↦ (hg i).2).trans_eq (by simp)⟩

private theorem lost_mem (z : Assignment n) (S : Multiset (RandomClause n k)) :
    lost z S ∈ Set.Icc (0 : ℝ) n := by
  unfold lost
  split
  · exact total_mem fun _ ↦ by split <;> simp
  · simp

private theorem loss_cover (z : Assignment n) (S : Multiset (RandomClause n k)) :
    (n : ℝ) ≤ treeTotal 1 z S + (∑ v, rootRisk 1 z v S) + lost z S + rare z S * n := by
  classical
  by_cases h : ((forcedVars z S).card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n
  · rw [lost, ite_eq_left h, rare, ite_eq_right (not_lt.mpr h), zero_mul, add_zero]
    change (n : ℝ) ≤ (∑ v, treeRoot 1 z v S) + _ + _
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine le_trans (b := ∑ _ : Fin n, (1 : ℝ)) (by simp) (sum_le_sum ?_)
    intro v _
    rw [treeRoot_eq]
    simp only [rootRisk]
    split_ifs <;> norm_num
    simp_all
  · rw [rare, ite_eq_left (lt_of_not_ge h), one_mul]
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg (treeTotal_mem _ _ _).1
      (sum_nonneg fun i _ ↦ (rootRisk_mem 1 z i S).1)) (lost_mem _ _).1)

private theorem rare_small (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-10 * repairScale k ^ 8 * n) ≤ 1 / 32 := by
  have h := (repairScale_bounds hk).1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (32 / repairScale k ^ 8)] with n hn
  have hi := (div_le_iff₀ (by positivity)).mp hn
  rw [neg_mul, neg_mul, Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [hi, Real.add_one_le_exp (10 * repairScale k ^ 8 * n)]

/-- The finite model has an abundance of depth-one trees. This proof does
not compare the exploration to a limiting branching process. -/
theorem eventual_star_mean :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ unforcedDensity k → ∀ z : Assignment n,
      poissonMass (clauseWeight hkn) (fun S ↦ ∑ v, rootRisk 1 z v S) m ≤ (n : ℝ) / 32 →
        7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight hkn) (treeTotal 1 z) m := by
  classical
  filter_upwards [eventual_unforced_tail, eventual_star_rate, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with k ht hi hk hl
  change 1 ≤ Real.log k at hl
  have hs : 0 < ⌊Real.log k ^ 6⌋₊ := Nat.floor_pos.mpr (one_le_pow₀ hl)
  filter_upwards [ht, rare_small hk] with n ht' hr
  intro hkn m hm z hb
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine mean_of_charges hkn m hn _ _ (lost z) (rare z) (treeTotal_mem 1 z)
    (fun S ↦ total_mem fun v ↦ rootRisk_mem 1 z v S) (lost_mem z)
    (fun S ↦ by unfold rare; split <;> simp) (loss_cover z) hb ?_ ((ht' hkn m hm z).trans hr)
  refine charged_fraction hkn m hn _ (lost_mem z) (starCharge z) ?_ (hi n hkn m hm z)
  intro j d
  by_cases h : ((forcedVars z (bag d)).card : ℝ) ≤ (1 - Real.log k ^ 10 / (2 * k)) * n
  · simp only [lost, starCharge, h, ↓reduceIte]
    exact starLoss_le z d hs
  · simp [lost, starCharge, h]

end

end

end Papers.arxiv_2611_05981.LocalRepair
