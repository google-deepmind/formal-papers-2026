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

public import Papers.arxiv_2611_05981.PlantedRecIntensity
public import Papers.arxiv_2611_05981.PlantedRecScalar

/-!
# The uniform one-step approximation of Lemma 4.3
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Comparison

variable {L U : ℝ} {μ : ProbabilityMeasure BitProb} {d : ℕ} {ψ : BitProb → ℝ}

/-- The parameter associated to the current degree and intensity. -/
@[expose] def beta (d : ℕ) (L : ℝ) := d * L * exp (-L)

theorem rate_risk (μ : ProbabilityMeasure BitProb) (d : ℕ) (L : ℝ) :
    rate d L * mean (riskLaw μ d) (fun q ↦ (q : ℝ)) = 2 * L := by
  rw [risk_fair, rate, pow_succ, div_pow, one_pow]
  field_simp

theorem exact_action (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L)
    (hm : Measurable ψ) (hb : ∀ q, |ψ q| ≤ 1) (hz : ψ 0 = 0) (ho : ψ 1 = 0) :
    d * L * direct μ d L ψ =
      action (beta d L) (loss (effective μ d L)) (effective μ d L) (probe ψ) := by
  rw [direct_series μ d L hm hb, full_series _ (rate_nonneg d hL) (probe_good hm hb)
    (probe_killed hz ho) unit_box, rate_risk, action, effective, beta]
  simp only [← mul_assoc, ← exp_add]
  rw [show L - rate d L + (rate d L - 2 * L - loss (interior (rate d L / 4) (riskLaw μ d))) =
    -L + -loss (interior (rate d L / 4) (riskLaw μ d)) by ring, exp_add (-L)]
  ring

theorem input_action (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 0 ≤ L)
    (ψ : BitProb → ℝ) :
    reference (beta d L) (input μ d L) ψ =
      action (beta d L) (loss (input μ d L)) (input μ d L) (probe ψ) := by
  rw [reference, action, input, input_loss μ (by positivity), neg_mul]
  rfl

/-- Explicit uniform constant in the error estimate in Lemma 4.3. -/
@[expose] def errorFactor (β U : ℝ) :=
  48 * β * exp (6 * U) * exp (1 + 4 * (U * exp (6 * U)))

theorem planted_error (μ : ProbabilityMeasure BitProb) (d : ℕ) (hL : 1 ≤ L)
    (hu : d * L * fraction μ ≤ U) (hm : Measurable ψ)
    (hb : ∀ q, |ψ q| ≤ 1) (hz : ψ 0 = 0) (ho : ψ 1 = 0) :
    |d * L * direct μ d L ψ - reference (beta d L) (input μ d L) ψ| ≤
      errorFactor (beta d L) U * ((d * L * fraction μ) ^ 2 / L) := by
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hp := (fraction_mem μ).1
  have hu₀ : 0 ≤ U := (by positivity : 0 ≤ d * L * fraction μ).trans hu
  have hb₀ : 0 ≤ beta d L := by unfold beta; positivity
  have hr : exp (6 * d * fraction μ) ≤ exp (6 * U) := by
    rw [mul_assoc]
    have hf : d * fraction μ ≤ U := by
      refine le_trans ?_ hu
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) hp
    gcongr
  have h₁ : (effective μ d L).real Set.univ ≤ U * exp (6 * U) :=
    (effective_mass μ d hl.le).trans (mul_le_mul hu hr (exp_pos _).le hu₀)
  have h₂ : (input μ d L).real Set.univ ≤ U * exp (6 * U) := by
    rw [input_mass μ d hl.le]
    exact hu.trans (le_mul_of_one_le_right hu₀ (one_le_exp_iff.mpr (by positivity)))
  have hc := effective_close μ d hl
  rw [exact_action μ d hl.le hm hb hz ho, input_action μ d hl.le]
  refine (hc.action_bound (by positivity) h₁ h₂ (loss_pos _) (loss_pos _) hc.loss
    (abs_of_nonneg hb₀).le (probe_good hm hb)).trans ?_
  rw [sub_self, abs_zero, zero_add]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 6))
        (by positivity : 0 ≤ (d * L * fraction μ) ^ 2 / L))
      (by positivity : 0 ≤ 8 * beta d L)) (exp_pos _).le).trans_eq ?_
  unfold errorFactor
  ring

end

end

end Papers.arxiv_2611_05981.PlantedRec
