/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.OutlierSignalResidue
public import Papers.arxiv_2612_50207.OutlierDetDerivative
public import Papers.arxiv_2612_50207.OutlierSchurResidue
import Mathlib.Tactic

/-! # The informative fresh-score covariance in Proposition A.2 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix

/-- The informative covariance in Proposition A.2, evaluated at the signal coordinate.
The two partial derivatives hold both ridge penalties fixed. -/
noncomputable def outlierScoreCovariance (g k ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := performanceCoordinate g k ρ p
  let s := scalarSpectral g k p.1 p.2 w
  let u₀ := scalarXi g p.1 w / s
  let v₀ := scalarXi k p.2 w / s
  let L := fun a ↦ Real.log (scalarSpectralSq g k p.1 p.2 a)
  let R := fun a ↦ Real.log (scalarCriticalSquaredCorrelation g k p.1 p.2 a)
  (u₀*v₀*s/(2*w)) * (deriv L w / deriv R w)

private theorem scalar_covariance_of_det_slope {r w z d s l b : ℝ}
    (hw : w ≠ 0) (hz : z ≠ 0) (hd : d ≠ 0) (hb : b ≠ 0)
    (he : d*(s*l/2) = (r*b)*(w/z)^2) :
    r*w/(z*d) = z*s/(2*w)*(l/b) := by
  calc
    _ = ((r*b)*(w/z)^2) * (z/(w*d*b)) := by field_simp
    _ = (d*(s*l/2)) * (z/(w*d*b)) := by rw [he]
    _ = _ := by field_simp

/-- Above threshold, the scalar covariance equals the positive numerator of the
weighted off-diagonal adjugate divided by the derivative of the Schur determinant. -/
private theorem outlierScoreCovariance_eq_det_ratio {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let w := performanceCoordinate g k ρ (x,y)
    let s := scalarSpectral g k x y w
    let z := exteriorTracePair g k x y s
    let d := deriv (fun t ↦ (outlierSignalSchur g k x y ρ t).det) s
    outlierScoreCovariance g k ρ (x,y) = ρ^2*w/((z.1*z.2)*d) := by
  intro w s z d
  obtain ⟨hw,_⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy hsup
  obtain ⟨hes,_,hd,_⟩ := outlierSignalSchur_simple_zero hg hk hx hy hsup
  obtain ⟨hu,hv,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy hes
  obtain ⟨hlog,hneg⟩ := log_scalarCriticalSquaredCorrelation_hasDerivAt (p := (x,y))
    hg hk hx hy hw.1
  have hW : exteriorScalarInverse g k (x,y) s = w :=
    (existsUnique_exterior_scalar hg hk hx hy hes).unique
      (exteriorScalarInverse_spec hg hk hx hy hes) ⟨hw,rfl⟩
  have he := (scalar_covariance_of_det_slope hw.1.ne' (mul_pos hu hv).ne' hd.ne'
    (hlog.deriv.trans_lt hneg).ne (outlierSignalSchur_det_deriv_mul_logSpectral hg hk hx hy hsup)).symm
  change z.1*z.2*s/(2*w)*_ = ρ^2*w/((z.1*z.2)*d) at he
  conv at he => lhs; simp only [z, exteriorTracePair,hW]
  exact he

/-- Multiplying the off-diagonal residue by the population correlation gives the
explicit informative covariance, for either sign of the population correlation. -/
theorem outlier_offDiagonal_residue {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    let w := performanceCoordinate g k ρ (x,y)
    let s := scalarSpectral g k x y w
    let S := outlierSignalSchur g k x y ρ
    let D : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ deriv (fun t ↦ S t i j) s
    ∀ h : Fin 2 → ℝ, h ⬝ᵥ h = 1 → S s *ᵥ h = 0 →
      ρ * ((h ⬝ᵥ (D *ᵥ h))⁻¹ • vecMulVec h h) 0 1 = outlierScoreCovariance g k ρ (x,y) := by
  intro w s S D h hn hker
  let z := exteriorTracePair g k x y s
  let δ := deriv (fun t ↦ (S t).det) s
  obtain ⟨hes,_,hslope,hd,_⟩ := outlierSignalSchur_simple_zero hg hk hx hy hsup
  obtain ⟨hu,hv,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy hes
  obtain ⟨hw,_⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy hsup
  have hW : exteriorScalarInverse g k (x,y) s = w :=
    (existsUnique_exterior_scalar hg hk hx hy hes).unique
      (exteriorScalarInverse_spec hg hk hx hy hes) ⟨hw,rfl⟩
  have hsym : S s 1 0 = S s 0 1 := rfl
  have hdet : δ = (S s).trace * (h ⬝ᵥ (D *ᵥ h)) :=
    (hasDerivAt_det_of_unit_null (fun i j ↦ (hd i j).hasDerivAt) hsym hn hker).deriv
  have hden : 0 < h ⬝ᵥ (D *ᵥ h) :=
    (outlierSignalSchur_inverse_residue hg hk hx hy hsup h hn hker).1
  have hcof := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1)
    (signal_adjugate_of_unit_null hsym hn hker)
  have hnume : -S s 0 1 = (S s).trace * (h 0 * h 1) := by
    simpa [adjugate_fin_two, vecMulVec_apply] using hcof
  have hoff : -S s 0 1 = ρ*w/(z.1*z.2) := by
    change -(-ρ * exteriorScalarInverse g k (x,y) s / (z.1*z.2)) = _
    rw [hW]; ring
  rw [outlierScoreCovariance_eq_det_ratio hg hk hx hy hsup]
  change ρ * ((h ⬝ᵥ (D *ᵥ h))⁻¹ * (h 0*h 1)) = ρ^2*w/((z.1*z.2)*δ)
  rw [← div_div]
  apply (eq_div_iff (show δ ≠ 0 from hslope.ne')).mpr
  rw [hdet]
  calc
    _ = ρ * ((S s).trace * (h 0 * h 1)) := by field_simp [hden.ne']
    _ = ρ^2*w/(z.1*z.2) := by rw [← hnume,hoff]; ring

/-- The limiting fresh-score covariance is strictly positive above threshold. -/
theorem outlierScoreCovariance_pos {g k x y ρ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hsup : scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y)) < ρ^2) :
    0 < outlierScoreCovariance g k ρ (x,y) := by
  obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy hsup
  obtain ⟨hes,_,hd,_⟩ := outlierSignalSchur_simple_zero hg hk hx hy hsup
  obtain ⟨hu,hv,_⟩ := exteriorTracePair_dyson_spec hg hk hx hy hes
  have hρ : 0 < ρ^2 := by
    rw [← hr]
    unfold scalarCriticalSquaredCorrelation
    apply div_pos (mul_pos (mul_pos hg hk) (by linarith only [hw.1]))
    exact mul_pos (mul_pos hw.1
      (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hg hx hw.1.le).2.1).1))
      (sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hk hy hw.1.le).2.1).1)
  rw [outlierScoreCovariance_eq_det_ratio hg hk hx hy hsup]
  exact div_pos (mul_pos hρ hw.1) (mul_pos (mul_pos hu hv) hd)

end Papers.arxiv_2612_50207.SphericalDesign
