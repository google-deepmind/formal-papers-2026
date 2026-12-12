/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CQContinuityTheorem
public import Papers.arxiv_2611_30220.FixedMarginalBound
public import Papers.arxiv_2611_30220.FixedMarginalSpectrum
public import Papers.arxiv_2611_30220.CalibratedDiscrimination
public import Papers.arxiv_2611_30220.CalibratedInverse

/-! # Dilution of the calibrated error bound (Corollary 26) -/
public section
noncomputable section
namespace Papers.arxiv_2611_30220.Ancilla

open Matrix Set ClassicalCurve ConditionalContinuity Measurement SpectralContinuity
open Representations MixedQubit Continuity
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

/-- At fixed ancillary dimension the calibrated curve is bounded by error divided by dimension. -/
theorem maximallyMixed_calibratedPhi_le (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (m : ℕ) {e : ℝ} (he : e ∈ Icc 0 (uniformError m)) :
    calibratedPhi (uniformMatrix C) m e ≤ e / (Fintype.card C : ℝ) := by
  let X := Option (Fin (m+1))
  let U := uniformMatrix C
  let A (s : ℝ) (x : X) := extremalVector m s x • U
  have hU := uniformMatrix_density C
  have hp0 := extremal_probability m (u := 0) ⟨le_rfl, zero_le_one⟩
  have hpe := extremal_probability_admissible m he
  have hm (s : ℝ) (hp : extremalVector m s ∈ Set.range (simplexCoordinates X)) :
      ∑ x, A s x = U := by
    simp only [A, ← Finset.sum_smul, (mem_simplexWeights.mp hp).2, one_smul]
  have ha (s : ℝ) (hp : extremalVector m s ∈ Set.range (simplexCoordinates X)) (x : X) :
      (A s x).PosSemidef := hU.1.smul ((mem_simplexWeights.mp hp).1 x)
  have h := cq_fixed_marginal_bound X U (A e) (A 0) (ha _ hpe) (ha _ hp0)
    ((congrArg Matrix.trace (hm _ hpe)).trans hU.2) ((congrArg Matrix.trace (hm _ hp0)).trans hU.2)
    (hm _ hpe) (hm _ hp0)
  have hq (s : ℝ) (hp : extremalVector m s ∈ Set.range (simplexCoordinates X)) :
      blockConditionalQ (A s) = calibratedPhi U m s := by
    rw [blockConditionalQ_eq, conditionalQ, hm _ hp, show jointState (A s) = _ from
      joint_identical (extremalVector m s) U]
    rfl
  have hd : traceDistance (blockDiagonal (A e)) (blockDiagonal (A 0)) = e := by
    rw [blockDiagonal_eq_reindex_joint, blockDiagonal_eq_reindex_joint, traceDistance_reindex,
      show jointState (A e) = _ from joint_identical (extremalVector m e) U,
      show jointState (A 0) = _ from joint_identical (extremalVector m 0) U,
      traceDistance_product_right _ _ _ hU.1 hU.2, diagonal_traceDistance,
        extremal_totalVariation m he.1]
  rw [hq _ hp0, hq _ hpe, calibratedPhi_zero U hU.1, zero_sub, abs_neg, hd,
    spatialSign_norm_maximallyMixed] at h
  exact (le_abs_self _).trans (by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using h)

end Papers.arxiv_2611_30220.Ancilla
