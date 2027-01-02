/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ExpectedTraceSpectralInputs
import Mathlib.Tactic

/-! # The limiting inverse correction at the fitted leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The two marginal traces at the limiting fitted root. At the edge these are
the boundary values of the exterior branch. -/
noncomputable def fittedSchurMarginalTraces (g k ρ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let s := fullRootLimit g k ρ z
  let edge := candidateEdgeValues g k z
  if s = edge.1 then edge.2 else exteriorTracePair g k z.1 z.2 s

private theorem fitted_schur_factors {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1) :
    let s := fullRootLimit g k ρ z
    let E := dysonCoefficient s
    let F := schurTraceMatrixAt g k z s
    let G := fittedSchurTraceLimit g k ρ z
    let uv := fittedSchurMarginalTraces g k ρ z
    let D : Two := 1 + diagonal ![uv.1,uv.2] * E
    IsUnit E.det ∧ IsUnit D.det ∧ F = E*D⁻¹ ∧ 1+G*E = D⁻¹ := by
  intro s E F G uv D
  let edge := candidateEdgeValues g k z
  have es := candidateEdgeValues_spec hg hk hx hy
  have hs : edge.1 ≤ s := (fittedLeadingRoot_limit_edge (ρ := ρ) hg hk hx hy).1
  have hspos : 0 < s := es.1.1.trans_le hs
  have hsone : s < 1 := fullRootLimit_lt_one hg hk hx hy hρ.le
  have hsreg : s^2 ≠ 1 := by nlinarith [mul_pos (sub_pos.mpr hsone) (by linarith : 0 < 1+s)]
  have hE : IsUnit E.det := by
    rw [isUnit_iff_ne_zero]
    simpa [E,dysonCoefficient,det_fin_two,sq,sub_ne_zero] using hsreg
  have branch : F = dysonTraceMatrix s uv.1 uv.2 ∧ dysonDenom s uv.1 uv.2 ≠ 0 := by
    by_cases h : s = edge.1
    · have hv : uv = edge.2 := ite_eq_left h
      have hF : F = boundaryTraceMatrix g k z := ite_eq_left h
      rw [hv,hF,h]
      refine ⟨rfl, ?_⟩
      intro hd
      have hw := es.2.2.2.2
      change edge.2.1 * edge.2.2 / dysonDenom edge.1 edge.2.1 edge.2.2 = stationaryPoint g k z at hw
      rw [hd,div_zero] at hw
      exact (stationaryPoint_spec hg hk hx hy).1.ne' hw.symm
    · have ht := lt_of_le_of_ne hs (Ne.symm h)
      have hv : uv = exteriorTracePair g k z.1 z.2 s := ite_eq_right h
      have hF : F = dysonTraceMatrix s (exteriorTracePair g k z.1 z.2 s).1
          (exteriorTracePair g k z.1 z.2 s).2 := ite_eq_right h
      rw [hv,hF]
      exact ⟨rfl,(exteriorTracePair_dyson_spec hg hk hx hy ht).2.2.2.2⟩
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr ((det_dysonDenominator s uv.1 uv.2) ▸ branch.2)
  have hF : F = E*D⁻¹ := branch.1
  have cancel : E⁻¹*F = D⁻¹ := by
    rw [hF, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul E hE, one_mul]
  refine ⟨hE,hD,hF,?_⟩
  change 1 + (-E⁻¹ + E⁻¹*F*E⁻¹)*E = D⁻¹
  rw [cancel, Matrix.add_mul, neg_mul, Matrix.mul_assoc D⁻¹ E⁻¹ E,
    Matrix.nonsing_inv_mul E hE, mul_one]
  abel

/-- At or above the bulk edge, the inverse fitted correction is the identity
plus the marginal trace matrix times the coefficient matrix. -/
theorem fittedSchurCorrection_inverse {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1) :
    let s := fullRootLimit g k ρ z
    let E := dysonCoefficient s
    let F := schurTraceMatrixAt g k z s
    let G := fittedSchurTraceLimit g k ρ z
    let uv := fittedSchurMarginalTraces g k ρ z
    IsUnit (1+G*E) ∧ (1+G*E)⁻¹ = F⁻¹*E ∧ F⁻¹*E = 1+diagonal ![uv.1,uv.2]*E := by
  intro s E F G uv
  let D : Two := 1 + diagonal ![uv.1,uv.2] * E
  obtain ⟨hE,hD,hF,hG⟩ := fitted_schur_factors hg hk hx hy hρ
  change F = E*D⁻¹ at hF
  change 1+G*E = D⁻¹ at hG
  have hinv : F⁻¹*E = D := by
    rw [hF, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv D hD, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul E hE, mul_one]
  rw [hG]
  exact ⟨Matrix.isUnit_nonsing_inv_iff.mpr (D.isUnit_iff_isUnit_det.mpr hD),
    (D.nonsing_inv_nonsing_inv hD).trans hinv.symm, hinv⟩

/-- The limiting effective trace is invertible and factors as the coefficient
matrix times the matrix inverted in the fitted correction. -/
theorem fittedSchurTraceFactorization {g k ρ : ℝ} {z : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < z.1) (hy : 0 < z.2) (hρ : |ρ| < 1) :
    let s := fullRootLimit g k ρ z
    let E := dysonCoefficient s
    let F := schurTraceMatrixAt g k z s
    let G := fittedSchurTraceLimit g k ρ z
    IsUnit F ∧ F = E*(1+G*E) := by
  intro s E F G
  let uv := fittedSchurMarginalTraces g k ρ z
  let D : Two := 1 + diagonal ![uv.1,uv.2] * E
  obtain ⟨hE,hD,hF,hG⟩ := fitted_schur_factors hg hk hx hy hρ
  change F = E*D⁻¹ at hF
  change 1+G*E = D⁻¹ at hG
  rw [hG,hF]
  exact ⟨(E.isUnit_iff_isUnit_det.mpr hE).mul (Matrix.isUnit_nonsing_inv_iff.mpr
    (D.isUnit_iff_isUnit_det.mpr hD)),rfl⟩

end Papers.arxiv_2612_50207.SphericalDesign
