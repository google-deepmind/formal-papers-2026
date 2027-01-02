/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.EdgeCorrectedCovariance
public import Papers.arxiv_2612_50207.OutlierCovarianceScalars
public import Papers.arxiv_2612_50207.OutlierCovarianceAlgebra
import Mathlib.Tactic

/-! # The corrected score covariance at a separated leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

/-- At the separated root, the inverse correction uses the two marginal traces
evaluated at the signal coordinate. -/
private theorem outlier_correction_entries {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1)
    (he : (candidateEdgeValues g k z).1 < fullRootLimit g k ρ z)
    (hw : performanceCoordinate g k ρ z ∈ Set.Ioo 0 (stationaryPoint g k z)) :
    let w := performanceCoordinate g k ρ z
    let s := fullRootLimit g k ρ z
    let a := scalarXi g z.1 w
    let b := scalarXi k z.2 w
    (schurTraceMatrixAt g k z s)⁻¹ * dysonCoefficient s =
      !![1+a, -(a/s); -(b/s), 1+b] := by
  intro w s a b
  have hs : 0 < s := (candidateEdgeValues_spec hg hk hx hy).1.1.trans he
  have hW : exteriorScalarInverse g k z s = w :=
    (existsUnique_exterior_scalar hg hk hx hy he).unique (exteriorScalarInverse_spec hg hk hx hy he)
      ⟨hw, rfl⟩
  have htr : fittedSchurMarginalTraces g k ρ z = (a/s,b/s) := by
    calc
      _ = exteriorTracePair g k z.1 z.2 s := ite_eq_right he.ne'
      _ = _ := by
        change (scalarXi g z.1 (exteriorScalarInverse g k z s)/s,
          scalarXi k z.2 (exteriorScalarInverse g k z s)/s) = _
        rw [hW]
  rw [(fittedSchurCorrection_inverse hg hk hx hy hρ).2.2, htr]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, dysonCoefficient, s,
      div_mul_cancel₀ _ hs.ne']

/-- When the limiting leading root exceeds the bulk edge, the corrected training
covariance equals the joint covariance of the two scores on a fresh observation. -/
theorem limitingCorrectedScoreCovariance_eq_fresh_of_edge_lt {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1)
    (he : (candidateEdgeValues g k z).1 < fullRootLimit g k ρ z) :
    limitingCorrectedScoreCovariance g k ρ z = limitingScoreMatrix g k ρ z := by
  let w := performanceCoordinate g k ρ z
  let s := fullRootLimit g k ρ z
  let a := scalarXi g z.1 w
  let b := scalarXi k z.2 w
  let D (γ l : ℝ) := Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)
  let p := 1/D g z.1
  let q := 1/D k z.2
  let d := deriv (fun v ↦ Real.log (scalarSpectralSq g k z.1 z.2 v)) w /
    deriv (fun v ↦ Real.log (scalarCriticalSquaredCorrelation g k z.1 z.2 v)) w
  have hsup := (candidateEdge_lt_fullRootLimit_iff hg hk hx hy).mp he
  have hw := (performanceCoordinate_outlier_spec hg hk hx hy hsup).1
  have hs : 0 < s := (candidateEdgeValues_spec hg hk hx hy).1.1.trans he
  have hA := outlier_correction_entries hg hk hx hy hρ he hw
  have variance (j : Bool) := explicitScoreVariance_discriminant (ρ := ρ) j hg hk hx hy
  have hxv : explicitScoreVariance false g k ρ z = p*(1-a*d)/2 := by
    rw [variance false, ite_eq_left hsup]
    change (1-a*d)/(2*D g z.1) = (1/D g z.1)*(1-a*d)/2
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hyv : explicitScoreVariance true g k ρ z = q*(1-b*d)/2 := by
    rw [variance true, ite_eq_left hsup]
    change (1-b*d)/(2*D k z.2) = (1/D k z.2)*(1-b*d)/2
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hc : limitingScoreCovariance g k ρ z = a*b/(2*s*w)*d := by
    rw [limitingScoreCovariance_of_above_threshold hsup]
    change ((a/s)*(b/s)*s/(2*w))*d = _
    field_simp [hs.ne', hw.1.ne']
  unfold limitingCorrectedScoreCovariance limitingTrainingScoreCovariance limitingScoreMatrix
  dsimp only
  rw [hA, hxv, hyv, hc]
  exact outlierCovariance_congruence (scalarXi_spec hg hx hw.1.le).1
    (scalarXi_spec hk hy hw.1.le).1 hw.1 hs (outlierCovariance_spectral_sq hg hk hx hy hw.1)
    (outlierCovariance_penalty_slope hg hx hw.1) (outlierCovariance_penalty_slope hk hy hw.1)
    (outlierCovariance_slope_balance hg hk hx hy hw.1)

/-- Above threshold the off-diagonal entry equals the strictly positive covariance
given by the off-diagonal Schur residue in Proposition A.2. -/
theorem limitingCorrectedScoreCovariance_cross_of_edge_lt {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1)
    (he : (candidateEdgeValues g k z).1 < fullRootLimit g k ρ z) :
    limitingCorrectedScoreCovariance g k ρ z 0 1 = outlierScoreCovariance g k ρ z ∧
      0 < limitingCorrectedScoreCovariance g k ρ z 0 1 := by
  have hsup := (candidateEdge_lt_fullRootLimit_iff hg hk hx hy).mp he
  rw [limitingCorrectedScoreCovariance_eq_fresh_of_edge_lt hg hk hx hy hρ he]
  change limitingScoreCovariance g k ρ z = _ ∧ 0 < limitingScoreCovariance g k ρ z
  rw [limitingScoreCovariance_of_above_threshold hsup]
  exact ⟨rfl, outlierScoreCovariance_pos hg hk hx hy hsup⟩

/-- The correction recovers the limiting fresh-score covariance for every positive
penalty pair in the one-pair model, including the detection threshold. -/
theorem limitingCorrectedScoreCovariance_eq_fresh {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1) :
    limitingCorrectedScoreCovariance g k ρ z = limitingScoreMatrix g k ρ z := by
  by_cases he : (candidateEdgeValues g k z).1 < fullRootLimit g k ρ z
  · exact limitingCorrectedScoreCovariance_eq_fresh_of_edge_lt hg hk hx hy hρ he
  · exact limitingCorrectedScoreCovariance_eq_fresh_of_le_critical hg hk hx hy
      (le_of_not_gt (fun h ↦ he ((candidateEdge_lt_fullRootLimit_iff hg hk hx hy).mpr h)))

end Papers.arxiv_2612_50207.SphericalDesign
