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

public import Papers.arxiv_2611_05981.PlantedRecSeries

/-!
# Removing hard and zero-product clauses from the generator
-/

namespace Papers.arxiv_2611_05981.PlantedRec

public section

noncomputable section

open Real Filter MeasureTheory Pinning Weak
open scoped Topology ENNReal

open Comparison

variable {σ : ProbabilityMeasure BitProb} {f : Score} {w : ℝ × ℝ} {C D : ℝ}

theorem val_abs (q : BitProb) : |(q : ℝ)| ≤ 1 :=
  (abs_of_nonneg q.property.1).le.trans q.property.2

theorem comp_abs (q : BitProb) : |1 - (q : ℝ)| ≤ 1 :=
  (abs_of_nonneg (sub_nonneg.mpr q.property.2)).le.trans (sub_le_self _ q.property.1)

theorem soft_mul {g : BitProb → ℝ} (h : ∀ q, |g q| ≤ C) (q : BitProb) :
    |soft q * g q| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (soft_abs _)).trans (h _)

theorem split_move (hk : Killed f) (hw : Box w) (q : BitProb) :
    move f w q = (1 - (q : ℝ) - soft q * (1 - (q : ℝ))) * f w + soft q * move f w q := by
  by_cases h : q = 0 ∨ q = 1
  · rcases h with h|h
    · simp [h, move_zero, soft]
    simp [h, hk.move_one hw, soft]
  simp [soft, h]

theorem clause_split (σ : ProbabilityMeasure BitProb) (hf : Good f C)
    (hk : Killed f) (hw : Box w) :
    clause σ f w = (1 - mean σ (fun q ↦ (q : ℝ)) -
        mean σ (fun q ↦ soft q * (1 - (q : ℝ)))) * f w +
      mean σ (fun q ↦ soft q * move f w q) := by
  have hq : Integrable (fun q : BitProb ↦ (q : ℝ)) (σ : Measure BitProb) :=
    int_of_bound _ measurable_subtype_coe val_abs
  have hc : Integrable (fun q : BitProb ↦ soft q * (1 - (q : ℝ))) (σ : Measure BitProb) :=
    int_of_bound _ (soft_measurable.mul (measurable_const.sub measurable_subtype_coe))
      (soft_mul comp_abs)
  have hm : Integrable (fun q ↦ soft q * move f w q) (σ : Measure BitProb) :=
    int_of_bound _ (soft_measurable.mul (move_at hf.meas w))
      (soft_mul (move_bound hf.bound hw))
  have h₁ : Integrable (fun q : BitProb ↦ 1 - (q : ℝ)) (σ : Measure BitProb) :=
    (integrable_const 1).sub hq
  have h₂ : Integrable (fun q : BitProb ↦
      (1 - (q : ℝ) - soft q * (1 - (q : ℝ))) * f w) (σ : Measure BitProb) :=
    (h₁.sub hc).mul_const _
  rw [clause]
  conv_lhs => rw [funext (split_move hk hw)]
  unfold mean
  rw [integral_add h₂ hm, integral_mul_const,
    integral_sub h₁ hc, integral_sub (integrable_const _) hq]
  simp

theorem full_split (hD : 0 ≤ D) (σ : ProbabilityMeasure BitProb)
    (hf : Good f C) (hk : Killed f) (hw : Box w) :
    fullOp D σ f w =
      (D - D * mean σ (fun q ↦ (q : ℝ)) - loss (interior (D / 4) σ)) * f w +
      refOp (interior (D / 4) σ) f w := by
  have hp : 0 ≤ D / 4 := by positivity
  rw [fullOp, clause_split σ hf hk hw, loss, refOp, interior_test hp, interior_test hp]
  ring

theorem Good.full_good (hf : Good f C) (σ : ProbabilityMeasure BitProb) (D : ℝ) :
    Good (fullOp D σ f) (|D| * C) where
  meas := measurable_const.mul (hf.clause_good σ).meas
  bound w hw := by
    rw [fullOp, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hf.clause_good σ).bound w hw) (abs_nonneg _)

theorem Good.full_power_good (hf : Good f C) (σ : ProbabilityMeasure BitProb) (D : ℝ) (n : ℕ) :
    Good ((fullOp D σ)^[n] f) (|D| ^ n * C) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; exact ih.full_good _ _

theorem Killed.full_power_killed (hk : Killed f) (σ : ProbabilityMeasure BitProb) (D : ℝ)
    (n : ℕ) : Killed ((fullOp D σ)^[n] f) := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro w hw he
    rw [fullOp, ih.clause_killed σ w hw he, mul_zero]

theorem ref_scale (ν : Measure BitProb) (c : ℝ) (f : Score) (w : ℝ × ℝ) :
    refOp ν (fun x ↦ c * f x) w = c * refOp ν f w := by
  have he (q : BitProb) : move (fun x ↦ c * f x) w q = c * move f w q := by
    rw [move, move]
    ring
  rw [refOp, funext he, integral_const_mul, refOp]
  ring

end

end

end Papers.arxiv_2611_05981.PlantedRec
