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

public import Papers.arxiv_2611_05981.RepairFractional

/-!
# Repair succeeds at every admissible real Poisson mean
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Real Finset Filter Augmentation ConnectEvents Spread Escape Connectivity
open scoped NNReal

theorem eventual_rounding :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      0 < n ∧ 1 ≤ (n : ℝ) * repairDensity k ∧ 4 ≤ repairScale k ^ 8 * n := by
  filter_upwards [ForcingDrift.eventually_large] with k hk
  have hd : 0 < repairDensity k := by
    rw [repairDensity_eq hk.hk]
    exact mul_pos (div_pos (by positivity) hk.kpos) hk.mean_pos
  have hp := (repairScale_bounds hk.hk).1
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (1 / repairDensity k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (4 / repairScale k ^ 8)] with n hn h₁ h₂
  exact ⟨hn, (div_le_iff₀ hd).mp h₁,
    ((div_le_iff₀ (pow_pos hp 8)).mp h₂).trans_eq (mul_comm _ _)⟩

/-- Lemma 7.4 including nonintegral means, with the same exponent as for
integer clause counts. The exceptional event tests all allowed sets at once. -/
theorem real_repair :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (a : ℝ≥0),
      (a : ℝ) / n ≤ repairDensity k → ∀ (z : Assignment n) (t D : ℕ) (η : ℝ),
      Neighborhood.avg (PoissonSupport.atom a) (fixedMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (regularSet n k D (repairScale k) η)
          (rule k) z)) ≤ exp (-(repairScale k ^ 8) * n) := by
  filter_upwards [eventual_rounding, repair_margin] with k hr hp
  filter_upwards [hr, hp] with n hr' hp' hkn a ha z t D η
  obtain ⟨m, hm, hu, he⟩ := round_mean hr'.1 hr'.2.1 ha
  exact change_mean hr'.2.2 hm (he.trans (by norm_num))
    (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    (fun _ ↦ scheduleRate_mem _) (hp' hkn m hu z t D η)

end

end

end Papers.arxiv_2611_05981.LocalRepair
