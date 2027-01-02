/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PooledScores
public import Papers.arxiv_2612_50207.PooledMomentBounds
import Mathlib.Tactic

/-! # Pooled approximation of the deleted score moments -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Rows" => Fin n → EuclideanSpace ℝ I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "design" r => viewData (observationColumns r) id

/-- Total squared discrepancy between the rescaled deleted scores and the common trace correction. -/
noncomputable def pooledSquaredScoreError (dim : 2 ≤ N) (x y : ℝ) (r : Rows) : ℝ :=
  let Z := design r
  let A := (traceCorrectionMatrix dim x y Z)⁻¹
  ∑ i, ‖rescaledDeletedScore dim x y Z i - toLp 2 (A *ᵥ ofLp (fullLeadingScore dim x y Z i))‖^2

/-- Operator norm of the error made by using the trace-corrected training covariance. -/
noncomputable def pooledCovarianceError (dim : 2 ≤ N) (x y : ℝ) (r : Rows) : ℝ :=
  let Z := design r
  let A := (traceCorrectionMatrix dim x y Z)⁻¹
  ‖pooledScoreMoment (rescaledDeletedScore dim x y Z) - A * trainingScoreCovariance dim x y Z * Aᵀ‖

theorem measurable_selected_directions (dim : 2 ≤ N) (x y : ℝ) (i : Fin n) :
    Measurable (fun r : Rows ↦ selectedRidgeDirection x y ((0 : Fin 2).castLE dim) (empiricalGram (design r))) ∧
      Measurable (fun r : Rows ↦ rescaledDeletedDirection dim x y (design r) i) := by
  let k := (0 : Fin 2).castLE dim
  let S := fun r : Rows ↦ empiricalGram (design r)
  let w := fun r : Rows ↦ selectedRidgeDirection x y k (S r)
  let v := fun r : Rows ↦ selectedRidgeDirection x y k (leaveOneOutGram (design r) i)
  have hS : Measurable S := by
    apply measurable_jointGram.comp
    unfold observationColumns; fun_prop
  have hw : Measurable w := (measurable_selectedRidgeDirection _ _ _).comp hS
  have hv : Measurable v := (measurable_selectedRidgeDirection _ _ _).comp (measurable_leaveOneOutGram_rows i)
  have hB : Measurable (fun s : Matrix I I ℝ ↦ ridgeMatrix s.toBlocks₁₁ s.toBlocks₂₂ x y) := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    cases a <;> cases b <;> simp [ridgeMatrix, toBlocks₁₁, toBlocks₂₂] <;> fun_prop
  have hc : Measurable (fun r : Rows ↦ deletedLeadingCoefficient dim x y (design r) i) := by
    change Measurable (fun r ↦ (w r) ⬝ᵥ (ridgeMatrix (S r).toBlocks₁₁ (S r).toBlocks₂₂ x y *ᵥ v r))
    simp only [dotProduct, mulVec]
    refine Finset.measurable_fun_sum _ fun a _ ↦ ((measurable_pi_apply a).comp hw).mul ?_
    refine Finset.measurable_fun_sum _ fun b _ ↦ Measurable.mul ?_ ((measurable_pi_apply b).comp hv)
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hB.comp hS))
  exact ⟨hw,hc.inv.smul hv⟩

theorem measurable_row_score (w : Rows → I → ℝ) (hw : Measurable w) (i : Fin n) :
    Measurable (fun r : Rows ↦ rowScore ((design r).submatrix id Sum.inl)
      ((design r).submatrix id Sum.inr) (w r) i) := by
  simp_rw [rowScore_eq]
  apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro a
  fin_cases a
  · change Measurable (fun r : Rows ↦ (√(n:ℝ))⁻¹ * ∑ j, r i (Sum.inl j) * w r (Sum.inl j))
    fun_prop
  · change Measurable (fun r : Rows ↦ (√(n:ℝ))⁻¹ * ∑ j, r i (Sum.inr j) * w r (Sum.inr j))
    fun_prop

theorem measurable_trace_inverse (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (fun r : Rows ↦ (traceCorrectionMatrix dim x y (design r))⁻¹) := by
  have hi : Measurable (fun M : Two ↦ M⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact hi.comp (measurable_traceCorrection_factors (n := n) dim x y).1

theorem measurable_score_action (M : Rows → Two) (v : Rows → V)
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun r ↦ toLp 2 (M r *ᵥ ofLp (v r))) := by
  apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro a
  simp only [mulVec,dotProduct]
  exact Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply a).comp hM)).mul
      ((by fun_prop : Measurable (fun v : V ↦ v j)).comp hv)

theorem measurable_moment {Ω : Type*} [MeasurableSpace Ω] (v : Fin n → Ω → V)
    (hv : ∀ i, Measurable (v i)) : Measurable (fun r ↦ pooledScoreMoment (fun i ↦ v i r)) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  simp only [pooledScoreMoment, Matrix.sum_apply, vecMulVec_apply]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    ((by fun_prop : Measurable (fun z : V ↦ z a)).comp (hv i)).mul
      ((by fun_prop : Measurable (fun z : V ↦ z b)).comp (hv i))

theorem measurable_fitted_scores (dim : 2 ≤ N) (x y : ℝ) (i : Fin n) :
    Measurable (fun r : Rows ↦ fullLeadingScore dim x y (design r) i) ∧
      Measurable (fun r : Rows ↦ rescaledDeletedScore dim x y (design r) i) := by
  obtain ⟨hf, hq⟩ := measurable_selected_directions dim x y i
  exact ⟨measurable_row_score _ hf i, measurable_row_score _ hq i⟩

theorem measurable_pooledSquaredScoreError (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (pooledSquaredScoreError (n := n) dim x y) := by
  unfold pooledSquaredScoreError
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  obtain ⟨hf, hq⟩ := measurable_fitted_scores dim x y i
  exact (hq.sub (measurable_score_action _ _ (measurable_trace_inverse dim x y) hf)).norm.pow_const 2

/-- Borel dependence of the matrix of rescaled held-out score moments on the observations. -/
theorem measurable_pooledDeletedScoreMoment (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (fun r : Rows ↦ pooledScoreMoment (rescaledDeletedScore dim x y (design r))) :=
  measurable_moment _ (fun i ↦ (measurable_fitted_scores dim x y i).2)

/-- Borel dependence of the trace-corrected training score covariance before the gap check. -/
theorem measurable_traceCovarianceProduct (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (fun r : Rows ↦
      let Z := design r
      let A := (traceCorrectionMatrix dim x y Z)⁻¹
      A * trainingScoreCovariance dim x y Z * Aᵀ) := by
  have hA := measurable_trace_inverse (n := n) dim x y
  have hAt : Measurable (fun r : Rows ↦ ((traceCorrectionMatrix dim x y (design r))⁻¹)ᵀ) := by
    apply Measurable.of_eval
    intro a
    apply Measurable.of_eval
    intro b
    exact (measurable_pi_apply a).comp ((measurable_pi_apply b).comp hA)
  have hV : Measurable (fun r : Rows ↦ trainingScoreCovariance dim x y (design r)) := by
    simp_rw [← sum_fullLeadingScore_outer_eq_trainingScoreCovariance]
    exact measurable_moment _ (fun i ↦ (measurable_fitted_scores dim x y i).1)
  exact (hA.mul hV).mul hAt

theorem measurable_pooledCovarianceError (dim : 2 ≤ N) (x y : ℝ) :
    Measurable (pooledCovarianceError (n := n) dim x y) :=
  ((measurable_pooledDeletedScoreMoment dim x y).sub (measurable_traceCovarianceProduct dim x y)).norm

/-- A uniform relative approximation for each deleted score gives simultaneous bounds
on the pooled squared score error and the pooled covariance error. -/
theorem pooledErrors_of_correctionBounds (dim : 2 ≤ N) {x y γ B ε η : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hγ : 0 < γ) (hB : 0 ≤ B) (hε : 0 ≤ ε) (r : Rows)
    (hb : exactDeletedCorrectionBounds dim x y γ B ε η r) :
    pooledSquaredScoreError dim x y r ≤ ε^2 ∧ pooledCovarianceError dim x y r ≤ ε*(2*B+ε) := by
  let Z := design r
  let h := fullLeadingScore dim x y Z
  let A := (traceCorrectionMatrix dim x y Z)⁻¹
  have hi := allDeletedScoreIdentities_of_correctionBounds dim hx hy hγ r hb
  have he := pooledScore_error_bounds h (rescaledDeletedScore dim x y Z) A hB hε hb.2.1
    (rescaledDeletedScore_error_le dim r hi hb) (sum_fullLeadingScore_normSq_le_one dim hx hy Z)
  have hV : pooledScoreMoment h = trainingScoreCovariance dim x y Z :=
    sum_fullLeadingScore_outer_eq_trainingScoreCovariance dim x y Z
  rw [hV] at he
  exact he

end Papers.arxiv_2612_50207
