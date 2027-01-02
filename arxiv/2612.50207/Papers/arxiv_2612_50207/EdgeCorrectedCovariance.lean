/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianTrainingMomentLimit
public import Papers.arxiv_2612_50207.FittedSchurCorrection
public import Papers.arxiv_2612_50207.EdgeCovarianceKernel
public import Papers.arxiv_2612_50207.EdgeCovarianceNormalization
public import Papers.arxiv_2612_50207.EdgeCovarianceCancellation
import Mathlib.Tactic

/-! # The corrected score covariance when the fitted root tends to the bulk edge -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The deterministic product A_* V_* A_*ᵀ in the uniform limit of the smoothed estimator. -/
noncomputable def limitingCorrectedScoreCovariance (g k ρ : ℝ) (z : ℝ × ℝ) : Two :=
  let s := fullRootLimit g k ρ z
  let A := (schurTraceMatrixAt g k z s)⁻¹ * dysonCoefficient s
  A * limitingTrainingScoreCovariance g k ρ z * Aᵀ

private theorem edge_factors {g k : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) :
    let (t,u,v) := candidateEdgeValues g k z
    dysonDenom t u v ≠ 0 ∧ (boundaryTraceMatrix g k z)⁻¹ * dysonCoefficient t =
      1 + diagonal ![u,v] * dysonCoefficient t := by
  let edge := candidateEdgeValues g k z
  let t := edge.1
  let u := edge.2.1
  let v := edge.2.2
  let E := dysonCoefficient t
  let A := 1 + diagonal ![u,v] * E
  have ⟨ht,_,_,_,hw⟩ := candidateEdgeValues_spec hg hk hx hy
  change t ∈ Set.Ioo 0 1 at ht
  change u*v/dysonDenom t u v = stationaryPoint g k z at hw
  have hd : dysonDenom t u v ≠ 0 := by
    intro hz
    rw [hz,div_zero] at hw
    exact (stationaryPoint_spec hg hk hx hy).1.ne' hw.symm
  have he : IsUnit E.det := by
    rw [isUnit_iff_ne_zero]
    have hsq : t^2 ≠ 1 := by
      nlinarith [mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1] : 0 < 1+t)]
    simpa [E,dysonCoefficient,det_fin_two,sq,sub_ne_zero] using hsq
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator t u v) ▸ hd)
  refine ⟨hd,?_⟩
  change (E * A⁻¹)⁻¹ * E = A
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv A ha, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul E he, mul_one]

/-- At a fitted root equal to the bulk edge, the correction sets the cross covariance
to zero and recovers the limiting variance in each view. -/
theorem limitingCorrectedScoreCovariance_eq_diagonal_of_edge {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hedge : fullRootLimit g k ρ z = (candidateEdgeValues g k z).1) :
    limitingCorrectedScoreCovariance g k ρ z =
      diagonal ![explicitScoreVariance false g k ρ z, explicitScoreVariance true g k ρ z] := by
  have hsub := (fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx hy).2.mp hedge
  obtain ⟨ht,hu,hv,hbulk,_⟩ := candidateEdgeValues_spec hg hk hx hy
  obtain ⟨hd,hA⟩ := edge_factors hg hk hx hy
  obtain ⟨hkx,hky⟩ := explicitScoreVariance_edge_kernel_entries hg hk hx hy hsub
  obtain ⟨hnx,hny⟩ := explicitScoreVariance_edge_marginals hg hk hx hy hsub
  have hcancel := edgeCovariance_cancellation_of_marginals ht.1.ne' hu.ne' hv.ne' hd hbulk
    hkx hky hnx hny
  let b := candidateEdgeValues g k z
  have hF : schurTraceMatrixAt g k z b.1 = boundaryTraceMatrix g k z := ite_eq_left rfl
  have hc : (boundaryTraceMatrix g k z)⁻¹ * dysonCoefficient b.1 =
      1 + diagonal ![b.2.1,b.2.2] * dysonCoefficient b.1 := hA
  unfold limitingCorrectedScoreCovariance limitingTrainingScoreCovariance
  rw [hedge]
  change ((schurTraceMatrixAt g k z b.1)⁻¹ * dysonCoefficient b.1) * _ *
    ((schurTraceMatrixAt g k z b.1)⁻¹ * dysonCoefficient b.1)ᵀ = _
  rw [hF, hc]
  exact hcancel

/-- The non-strict detection inequality includes the critical signal itself. -/
theorem limitingCorrectedScoreCovariance_eq_diagonal_of_le_critical {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)) :
    limitingCorrectedScoreCovariance g k ρ z =
      diagonal ![explicitScoreVariance false g k ρ z, explicitScoreVariance true g k ρ z] :=
  limitingCorrectedScoreCovariance_eq_diagonal_of_edge hg hk hx hy
    ((fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx hy).2.mpr hsub)

/-- The limit of the corrected training covariance agrees with the limiting covariance
on a fresh observation throughout the edge regime. -/
theorem limitingCorrectedScoreCovariance_eq_fresh_of_le_critical {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2)
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k z.1 z.2 (stationaryPoint g k z)) :
    limitingCorrectedScoreCovariance g k ρ z = limitingScoreMatrix g k ρ z := by
  rw [limitingCorrectedScoreCovariance_eq_diagonal_of_le_critical hg hk hx hy hsub]
  simp only [limitingScoreMatrix, limitingScoreCovariance_of_le_critical hsub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

end Papers.arxiv_2612_50207.SphericalDesign
