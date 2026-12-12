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

public import Papers.arxiv_2611_05981.RepairDistanceLaw
public import Papers.arxiv_2611_05981.RepairMean
public import Papers.arxiv_2611_05981.RepairAvoidTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local connectivity at the lower endpoint of Theorem 1.3

The diagonal comparison works at the original density. It suffices to
control the number of roots of small complete forcing trees, with no
change in the mean of the original formula.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Filter Connectivity ForcingDrift Augmentation

/-- The lower of the two density thresholds in the looseness theorem. -/
@[expose] noncomputable def loosenessLower (k : ℕ) : ℝ :=
  2 ^ k / (k : ℝ) * (Real.log k + Real.log (Real.log k) + 1 +
    (Real.log (Real.log k) + 1 / 2) / Real.log k -
    8 * Real.log (Real.log k) ^ 2 / Real.log k ^ 2)

theorem loosenessLower_le {k : ℕ} (hk : 2 ≤ k) : loosenessLower k ≤ repairDensity k := by
  rw [loosenessLower, repairDensity, ite_eq_left hk]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (sq_nonneg _)) (sq_nonneg _)

private theorem repair_le_count {k : ℕ} (hk : Large k) : repairDensity k ≤ countDensity k := by
  have hp := hk.kpos
  have hl : 4 ≤ Real.log k := by linarith only [hk.hl]
  have hh : mean k ≤ k / 4 := by nlinarith only [hk.mean_le, hk.hl, hk.hlk]
  rw [repairDensity_eq hk.hk, countDensity, ite_eq_left hk.hk, div_mul_eq_mul_div,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha : mean k / k ≤ 1 / 4 := (div_le_iff₀ hp).mpr (by linarith)
  have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hl
  linarith only [ha, hb, Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Lemma 7.13 at the full repair density, conditional on the packing
bound of Lemma 3.3. -/
theorem eventual_local_of_packing :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ repairDensity k → PackingBound hkn m → LocalLaw hkn m (repairScale k) := by
  filter_upwards [eventual_local_of_trees, eventually_large, eventually_ge_atTop 320]
    with k ht hk hk'
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  obtain ⟨hkn, h⟩ := h
  refine ⟨hkn, ?_⟩
  intro m hm hp
  exact h m (capacity hk hn hm) (hm.trans (repair_le_count hk)) hm (hp.trees hk')

/-- At the paper's stated lower threshold the only remaining input in
this reduction is a lower bound on the expected local tree score. -/
theorem eventual_local_of_mean :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ hkn : k ≤ n, ∀ m : ℕ,
      (m : ℝ) / n ≤ loosenessLower k →
      (∃ r : ℕ, 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊ ∧
        ∀ z, 7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight hkn) (treeTotal r z) m) →
      LocalLaw hkn m (repairScale k) := by
  filter_upwards [eventual_local_of_packing, eventual_packing_of_mean, eventually_large]
    with k hl ht hk
  filter_upwards [hl, ht, eventually_gt_atTop 0] with n h hp hn
  obtain ⟨hkn, h⟩ := h
  refine ⟨hkn, ?_⟩
  rintro m hm ⟨r, hr, he⟩
  have hd := hm.trans (loosenessLower_le hk.hk)
  exact h m hd (hp hkn m r (capacity hk hn hd) hr he)

end

end Papers.arxiv_2611_05981.LocalRepair
