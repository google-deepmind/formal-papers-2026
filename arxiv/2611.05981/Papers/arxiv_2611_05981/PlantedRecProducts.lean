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

public import Papers.arxiv_2611_05981.PlantedRecPair

/-!
# Control of multiple unfrozen children in one clause
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

variable {φ : BitProb → ℝ} {C : ℝ}

/-- Expectation scaled by the inverse probability of all fixed literals being false. -/
@[expose] def scaled (μ : ProbabilityMeasure BitProb) (d : ℕ) (φ : BitProb → ℝ) :=
  2 ^ d * mean (riskLaw μ d) φ

theorem scaled_zero (μ : ProbabilityMeasure BitProb) (hm : Measurable φ) (ho : φ 1 = 0) :
    scaled μ 0 φ = 0 := by rw [scaled, risk_zero μ hm, ho, mul_zero]

theorem scaled_step (μ : ProbabilityMeasure BitProb) (d : ℕ) (hm : Measurable φ)
    (hb : ∀ q, |φ q| ≤ C) (hz : φ 0 = 0) (ho : φ 1 = 0) :
    |scaled μ (d + 1) φ - (scaled μ d φ + 2 * mean (sym μ) φ)| ≤
      6 * C * fraction μ * scaled μ d soft := by
  have he : scaled μ (d + 1) φ - (scaled μ d φ + 2 * mean (sym μ) φ) =
      2 ^ (d + 1) * (mean (riskLaw μ (d + 1)) φ -
        (1 / 2 * mean (riskLaw μ d) φ + mean (sym μ) φ * (1 / 2) ^ d)) := by
    unfold scaled
    rw [pow_succ, div_pow, one_pow]
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (d + 1))]
  refine (mul_le_mul_of_nonneg_left (risk_defect μ d hm hb hz ho) (by positivity)).trans_eq ?_
  unfold scaled
  ring

theorem scaled_mass (μ : ProbabilityMeasure BitProb) (d : ℕ) :
    scaled μ d soft ≤ 2 * d * fraction μ * exp (6 * d * fraction μ) := by
  let p := fraction μ
  have hp : 0 ≤ p := (fraction_mem μ).1
  change _ ≤ 2 * d * p * exp (6 * d * p)
  induction d with
  | zero => simp only [scaled_zero μ soft_measurable soft_ends.2, Nat.cast_zero, mul_zero,
      zero_mul, le_refl]
  | succ d ih =>
    have he := (abs_le.mp
      (scaled_step μ d soft_measurable soft_abs soft_ends.1 soft_ends.2)).2
    have ha : scaled μ (d + 1) soft ≤
        (1 + 6 * p) * scaled μ d soft + 2 * p := by
      unfold p fraction
      unfold fraction at he
      linarith only [he]
    rw [Nat.cast_succ]
    have hu : (1 + 6 * p) ≤ exp (6 * p) := by
      rw [add_comm]
      exact add_one_le_exp _
    have ht : 6 * (d + 1 : ℝ) * p = 6 * d * p + 6 * p := by ring
    refine ha.trans ?_
    calc
      _ ≤ (1 + 6 * p) * (2 * d * p * exp (6 * d * p)) + 2 * p := by gcongr
      _ ≤ exp (6 * p) * (2 * d * p * exp (6 * d * p)) +
          2 * p * exp (6 * (d + 1 : ℝ) * p) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
        exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))
      _ = _ := by rw [ht, exp_add]; ring

theorem scaled_error (μ : ProbabilityMeasure BitProb) (d : ℕ) (hm : Measurable φ)
    (hc : 0 ≤ C) (hb : ∀ q, |φ q| ≤ C) (hz : φ 0 = 0) (ho : φ 1 = 0) :
    |scaled μ d φ - 2 * d * mean (sym μ) φ| ≤
      12 * (d * fraction μ) ^ 2 * exp (6 * d * fraction μ) * C := by
  have hp := (fraction_mem μ).1
  induction d with
  | zero => simp [scaled_zero μ hm ho]
  | succ d ih =>
    refine (abs_sub_le _ (scaled μ d φ + 2 * mean (sym μ) φ) _).trans ?_
    rw [Nat.cast_succ, show scaled μ d φ + 2 * mean (sym μ) φ -
      2 * (d + 1 : ℝ) * mean (sym μ) φ = scaled μ d φ - 2 * d * mean (sym μ) φ by ring]
    refine (add_le_add (scaled_step μ d hm hb hz ho) ih).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (scaled_mass μ d)
      (by positivity : 0 ≤ 6 * C * fraction μ)) le_rfl).trans ?_
    have ht : (d : ℝ) ≤ d + 1 := by linarith
    calc
      _ = 12 * ((d : ℝ) * (d + 1) * fraction μ ^ 2) *
          exp (6 * d * fraction μ) * C := by ring
      _ ≤ 12 * (((d : ℝ) + 1) * (d + 1) * fraction μ ^ 2) *
          exp (6 * (d + 1 : ℝ) * fraction μ) * C := by gcongr
      _ = _ := by ring

end

end

end Papers.arxiv_2611_05981.PlantedRec
