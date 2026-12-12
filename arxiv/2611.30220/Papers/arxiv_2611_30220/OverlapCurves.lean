/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Papers.arxiv_2611_30220.EqualPriorSubentropy
public import Papers.arxiv_2611_30220.ErrorCurveInverse
public import Papers.arxiv_2611_30220.CurveTangent

/-! The scalar overlap curves and the inverse subentropy bound on the
physical interval, expressed using the paper's ensemble quantities. -/
public section
noncomputable section
open Set
open scoped BigOperators
namespace Papers.arxiv_2611_30220.SmallOverlap
open Papers.arxiv_2611_30220.ClassicalCurve
open Papers.arxiv_2611_30220.Measurement
open Papers.arxiv_2611_30220.BinarySpectra
open Papers.arxiv_2611_30220.Helstrom
open Papers.arxiv_2611_30220.Pinching
open Measurement Representations


/-- Conditional subentropy of two equiprobable pure signals with overlap `s`. -/
@[expose] def conditionalCurve (s : ℝ) := phi 0 (1/2) - phi 0 ((1-s)/2)
/-- The Helstrom error of two equiprobable pure signals with overlap `s`. -/
@[expose] def errorCurve (s : ℝ) := (1-Real.sqrt (1-s^2))/2

/-- Both scalar functions are the original operational quantities. -/
theorem ensemble_curves {D : Type*} [Fintype D] [DecidableEq D] (v w : D → ℂ)
    (hv : amplitude v v = 1) (hw : amplitude w w = 1) :
    let s := ‖amplitude v w‖
    let A := binaryBlocks (1/2) v w
    conditionalQ A = conditionalCurve s ∧
    1-guessingProbability A = errorCurve s := by
  have h := phi_uniform_endpoint 0
  norm_num [uniformError,harmonic_succ,harmonic_zero] at h
  have hu : phi 0 (1/2) = Real.log 2-1/2 := by linarith
  simpa only [conditionalCurve,errorCurve,hu] using equal_prior_conditional_subentropy v w hv hw

theorem conditionalCurve_mem (s : Icc (0 : ℝ) 1) : conditionalCurve s ∈ curveRange 0 := by
  obtain ⟨v,w,hv,hw,hs⟩ := realize_overlap s.property
  have h := (ensemble_curves v w hv hw).1
  rw [hs] at h
  rw [← h]
  have hp : halfPrior ∈ Set.range (simplexCoordinates (Fin 2)) :=
    mem_simplexWeights.mpr ⟨halfPrior_nonneg, halfPrior_sum⟩
  have hS := purePair_density v w hv hw
  have hb := optimal_discrimination_bound 0 (by decide) halfPrior hp (purePair v w) hS
  have hr := optimal_error_range 0 (by decide) halfPrior hp (purePair v w) hS
  exact ⟨hb.1, hb.2.1.trans (phi_maps_to_curveRange 0 hr).2⟩
/-- Evaluate the genuine increasing-branch inverse at the conditional
subentropy. Its argument is in range on the entire physical interval. -/
@[expose] def subentropyBound (s : Icc (0 : ℝ) 1) :=
  phiInverse 0 (conditionalCurve s) (conditionalCurve_mem s)

theorem bound_nonneg_le_error (s : Icc (0 : ℝ) 1) :
    0 ≤ subentropyBound s ∧ subentropyBound s ≤ errorCurve s := by
  obtain ⟨v,w,hv,hw,hs⟩ := realize_overlap s.property
  obtain ⟨hq,he⟩ := ensemble_curves v w hv hw
  rw [hs] at hq he
  have hp : halfPrior ∈ Set.range (simplexCoordinates (Fin 2)) :=
    mem_simplexWeights.mpr ⟨halfPrior_nonneg, halfPrior_sum⟩
  have hS := purePair_density v w hv hw
  have hb := optimal_discrimination_bound 0 (by decide) halfPrior hp (purePair v w) hS
  have hr := optimal_error_range 0 (by decide) halfPrior hp (purePair v w) hS
  change 1 - guessingProbability (binaryBlocks (1/2) v w) ∈ _ at hr
  rw [he] at hr
  have hle : conditionalCurve s ≤ phi 0 (errorCurve s) := by
    rw [← hq, ← he]
    exact hb.2.1
  have hinv := phiInverse_mem 0 _ (conditionalCurve_mem s)
  refine ⟨hinv.1, ((phi_strictMono 0).le_iff_le hinv hr).mp ?_⟩
  change phi 0 (phiInverse 0 _ _) ≤ _
  rwa [phi_phiInverse]

theorem phi_bound (s : Icc (0 : ℝ) 1) : phi 0 (subentropyBound s) = conditionalCurve s :=
  phi_phiInverse 0 _ _

end Papers.arxiv_2611_30220.SmallOverlap
