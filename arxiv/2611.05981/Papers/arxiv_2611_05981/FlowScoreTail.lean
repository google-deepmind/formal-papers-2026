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

public import Papers.arxiv_2611_05981.FlowScoreMean
public import Papers.arxiv_2611_05981.FlowScoreExponent

/-!
# Concentration for every active score under arbitrary Poisson planting
-/

namespace Papers.arxiv_2611_05981.FlowScore

public section

noncomputable section

open Real Filter Finset Augmentation LocalRepair Neighborhood TreeFlow SoftField CoreLaw
open ProbabilityTheory
open scoped Topology NNReal

open Escape

variable {k : ℕ}

/-- Concentration uniformly in the density, root assignment, bounded radius,
and the choice of statistic of the truncated active neighborhood. -/
theorem score_tail (hk : 128 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ L ≤ 2 * k + 4, ∀ (h : k ≤ n) (α : ℝ≥0),
      rate k α ≤ k → ∀ (g : Scores n k), MarkedScore L g → ∀ (z : Assignment n) (b : ℝ),
        b + 1 / (k : ℝ) * n ≤ planted h α z (total g z) →
        planted h α z (fun S ↦ if total g z S < b then 1 else 0) ≤
          3 * exp (-exponent k L * n) := by
  refine (eventually_all_finite (Set.finite_Iic (2 * k + 4))).2 ?_
  intro L _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : 1 ≤ costBound k L := one_le_pow₀ hk'
  let ν : ℝ≥0 := (k : ℝ≥0) ^ 2 + 1
  have ht := padded_tail ν hL (by positivity : 0 < 1 / (k : ℝ))
    ((div_le_one (by positivity : 0 < (k : ℝ))).mpr hk')
  filter_upwards [ht] with n hn
  intro h α hr g hg z b hμ
  obtain ⟨v, hv, hv', he⟩ := padded (by omega) h z hr
  have hw := plantWeight_nonneg (by omega) h z
  have hs := sum_plantWeight (by omega) h z
  have hp := pad_bounded (by omega) hw hs hv hv' he (hg.bounds z)
    (fun S c ↦ (hg.insert z S c).1)
  have hmean : b + 1 / (k : ℝ) * n ≤ ∑' j, (poissonMeasure (ν * n)).real {j} *
      fixedMass v (total g z) j := hμ.trans_eq hp
  have ht' := hn v hv hv' (total g z) (hg.bounds z)
    (fun S c ↦ (hg.insert z S c).2.trans (cost_le (by omega) L)) b hmean
  have htest := poisson_pad (F := fun S ↦ if total g z S < b then 1 else 0)
    hw hs hv hv' he (fun S ↦ by split <;> simp)
    (fun S c hc ↦ by rw [(hg.insert z S c).1 hc])
  refine htest.le.trans (ht'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)))
  simpa only [ν, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one] using
    exponent_mul hk L n

theorem log_bound (hk : 128 ≤ k) : 2 * log k ≤ (k : ℝ) := by
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) / 2)
  rw [log_div (by positivity) (by norm_num)] at ht
  linarith only [ht, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Uniform concentration whenever the active tree payoff meets the stated target.
In particular the cutoff on n need not depend on the choice of depth or retention. -/
theorem concentration (hk : 128 ≤ k) (hl : 4 * (1 / (k : ℝ)) ≤ log k ^ 10 / k) :
    ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (α : ℝ≥0), rate k α ≤ 2 * log k →
      ∀ (r : ℕ) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → r + 1 ≤ 2 * k + 4 →
      log k ^ 10 / k ≤ mean (TreeFlow.active (k - 1)) k (rate k α) θ r →
      ∀ z : Assignment n,
        planted h α z (fun S ↦
          if (∑ o, Reveal.score r θ S z o) < log k ^ 10 / k * n / 2 then 1 else 0) ≤
          3 * exp (-exponent k (r + 1) * n) := by
  filter_upwards [eventual_scale (by omega : 8 ≤ k) (limit k), score_tail hk] with n hs ht
  intro h α hα r θ hp hr ha z
  simp only [← total_eq]
  refine ht (r + 1) hr h α (hα.trans (log_bound hk)) _ (Reveal.score_marked hp) z _ ?_
  have hg := mean_bound (by omega) (hs _ (rate_nonneg k α) hα) z hp hr hl ha
  linarith only [hg, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)]

end

end

end Papers.arxiv_2611_05981.FlowScore
