/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianPooledCovariance
import Mathlib.Tactic

/-! # The known-means trace-corrected covariance at a specified penalty pair -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "Z[" r "]" => viewData (observationColumns r) id
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The known-means estimate in (estimator). At a tied leading root the reduced inverse
is undefined. The ordinary matrix inverse also gives zero for a singular trace correction. -/
noncomputable def traceCorrectedScoreCovariance (dim : 2 ≤ N) (x y : ℝ) (r : Rows) : Two :=
  let Z := Z[r]
  let A := (traceCorrectionMatrix dim x y Z)⁻¹
  if 0 < leadingRidgeGap dim x y (empiricalGram Z) then A * trainingScoreCovariance dim x y Z * Aᵀ
  else 0

theorem traceCorrectedScoreCovariance_eq_zero_of_singular (dim : 2 ≤ N) (x y : ℝ) (r : Rows)
    (hs : ¬ IsUnit (traceCorrectionMatrix dim x y Z[r]).det) :
    traceCorrectedScoreCovariance dim x y r = 0 := by
  simp [traceCorrectedScoreCovariance, nonsing_inv_apply_not_isUnit _ hs]

theorem measurable_sampleRidgeGap (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (fun r : Rows ↦ leadingRidgeGap dim x y (empiricalGram Z[r])) := by
  apply (measurable_leadingRidgeGap dim x y).comp
  apply measurable_jointGram.comp
  unfold observationColumns
  fun_prop

theorem measurable_traceCorrectedScoreCovariance (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (traceCorrectedScoreCovariance (n := n) dim x y) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_sampleRidgeGap dim x y))
    (measurable_traceCovarianceProduct dim x y) measurable_const

/-- The operator norm on the two-score matrices is continuous in the four entries. -/
theorem scoreMatrix_small_of_small_entries {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > (0 : ℝ), ∀ A : Two, (∀ k l, |A k l| ≤ t) → ‖A‖ ≤ δ := by
  let F (v : (Fin 2 × Fin 2) → ℝ) : Two := fun k l ↦ v (k,l)
  have hF : Continuous F := continuous_matrix fun k l ↦ continuous_apply (k,l)
  obtain ⟨η,hη,h⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := 0)) δ hδ
  refine ⟨η/2, half_pos hη, fun A hA ↦ ?_⟩
  let v := fun s : Fin 2 × Fin 2 ↦ A s.1 s.2
  have hv : ‖v‖ < η := (pi_norm_lt_iff hη).2 fun s ↦ (hA s.1 s.2).trans_lt (half_lt_self hη)
  have hh := h (x := v) (by simpa using hv)
  change dist A 0 < δ at hh
  simpa using hh.le

end Papers.arxiv_2612_50207
