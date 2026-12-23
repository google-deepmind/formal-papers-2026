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

public import Papers.arxiv_2611_05981.EscapeMargin
public import Papers.arxiv_2611_05981.RepairMargin
public import Papers.arxiv_2611_05981.SupportTilt
public import Papers.arxiv_2611_05981.DensityExamples

/-!
# The full escape estimate for every Poisson mean
-/

namespace Papers.arxiv_2611_05981.Escape

public section

noncomputable section

open Real Finset Filter Augmentation Connectivity LocalRepair
open scoped NNReal

/-- Lemma 7.9. The time multiplier is uniform over the initial assignment
and all admissible densities, with the original local tree tolerance. -/
theorem real_escape :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, ∀ᶠ T : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (hkn : k ≤ n) (a : ℝ≥0), (a : ℝ) / n ≤ endpoint k →
        ∀ t : ℕ, T * n ≤ t → ∀ z,
          Neighborhood.avg (PoissonSupport.atom a) (fixedMass (clauseWeight hkn)
            (ConnectEvents.shortRate t k D (repairScale k) (treeTolerance k) z)) ≤
              exp (-4 * repairScale k ^ 10 * n) := by
  filter_upwards [escape_margin, Instances.lower, eventually_ge_atTop 2] with k he hl hk D
  have hp := (repairScale_bounds hk).1
  filter_upwards [he D] with T hT
  filter_upwards [hT, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (1 / (4 * repairScale k ^ 10))] with n he' hn hn' hkn a ha t ht z
  have hu : 1 ≤ (n : ℝ) * endpoint k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hl.1
  obtain ⟨m, hm, hd, hr⟩ := round_below hn hu ha
  have hD := (div_le_iff₀' (by positivity : 0 < 4 * repairScale k ^ 10)).mp hn'
  rw [show -4 * repairScale k ^ 10 * n = -(4 * repairScale k ^ 10 * n) by ring]
  refine PoissonSupport.tilt (b := m) (by simpa using hm) (by simpa using hr) hD
    (fixedMass_mem (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
      (fun _ ↦ ConnectEvents.scheduleRate_mem _)) ((he' hkn m hd t ht z).trans ?_)
  apply exp_monotone
  rw [mul_pow]
  linarith only [mul_nonneg (pow_nonneg hp.le 10) (Nat.cast_nonneg n)]

end

end

end Papers.arxiv_2611_05981.Escape
