/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceEquations
public import Papers.arxiv_2612_50207.InversePerturbationBounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Stability of the row contribution to the two bulk trace equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem coefficient_lower (t : ℝ) : (t-1) • (1 : Two) ≤ dysonCoefficient t := by
  let W : Two := !![1,-1;0,0]
  have he : dysonCoefficient t = Wᴴ*W + (t-1) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, dysonCoefficient, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  rw [he]
  exact le_add_of_nonneg_left (posSemidef_conjTranspose_mul_self W).nonneg

private theorem inverse_coefficient_lower {t : ℝ} (ht : 1 < t) :
    (1/(t+1)) • (1 : Two) ≤ (dysonCoefficient t)⁻¹ := by
  let W : Two := !![1,1;0,0]
  let P : Two := (1/(t+1)) • 1 + (1/(t^2-1)) • (Wᴴ*W)
  have ht' : 0 < t+1 := by linarith
  have hdet : 0 < t^2-1 := by nlinarith only [ht, sq_nonneg (t-1)]
  have hright : dysonCoefficient t * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, W, dysonCoefficient, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
      field_simp [ht'.ne',hdet.ne'] <;> ring
  rw [Matrix.inv_eq_right_inv hright]
  exact le_add_of_nonneg_right ((posSemidef_conjTranspose_mul_self W).smul (by positivity : 0 ≤ 1/(t^2-1))).nonneg

-- E⁻¹+M is positive definite even when M is singular.
private theorem row_eq_resolvent (t : ℝ) (M : Two) (hE : (dysonCoefficient t).PosDef)
    (hM : ((dysonCoefficient t)⁻¹ + M).PosDef) :
    let D := (dysonCoefficient t)⁻¹
    bulkDysonRowTerm t M = 1 - (D + M)⁻¹ * D := by
  intro D
  let E := dysonCoefficient t
  let A := 1 + E*M
  have hprod : E * (D+M) = A := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv E (E.isUnit_iff_isUnit_det.mp hE.isUnit)]
  have hA : IsUnit A := hprod ▸ hE.isUnit.mul hM.isUnit
  have hsum : A⁻¹ + E*(M*A⁻¹) = 1 := by
    have h := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
    simpa only [show A*A⁻¹ = (1+E*M)*A⁻¹ from rfl, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_assoc] using h
  have hinv : A⁻¹ = (D+M)⁻¹ * D := by rw [← hprod, Matrix.mul_inv_rev]
  change E*(M*A⁻¹) = 1 - (D+M)⁻¹ * D
  rw [← hinv, eq_sub_iff_add_eq, add_comm]
  exact hsum

/-- At fixed t>1 the row contribution has an explicit Lipschitz bound in
Euclidean operator norm, uniformly over the positive semidefinite cone. -/
theorem bulkDysonRowTerm_lipschitz_explicit {t : ℝ} (ht : 1 < t) {M N : Two}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    ‖bulkDysonRowTerm t M - bulkDysonRowTerm t N‖ ≤ ((t+1)^2/(t-1)) * ‖M-N‖ := by
  let D := (dysonCoefficient t)⁻¹
  have ⟨hE,hD⟩ := posDef_and_inverse_norm_of_lower_bound _ (sub_pos.mpr ht) (coefficient_lower t)
  have hpos : 0 < t+1 := by linarith
  have hle := inverse_coefficient_lower ht
  have bound (A : Two) (ha : A.PosSemidef) : (D+A).PosDef ∧ ‖(D+A)⁻¹‖ ≤ t+1 := by
    have h := posDef_and_inverse_norm_of_lower_bound _ (one_div_pos.mpr hpos)
      (hle.trans (le_add_of_nonneg_right ha.nonneg))
    simpa only [one_div, inv_inv] using h
  obtain ⟨hpM,hnM⟩ := bound M hM
  obtain ⟨hpN,hnN⟩ := bound N hN
  have he : bulkDysonRowTerm t M - bulkDysonRowTerm t N = ((D+N)⁻¹-(D+M)⁻¹)*D := by
    rw [row_eq_resolvent t M hE hpM, row_eq_resolvent t N hE hpN, Matrix.sub_mul]
    change (1-(D+M)⁻¹*D)-(1-(D+N)⁻¹*D) = _
    abel
  have hd := inverse_sub_opNorm_le (D+N) (D+M) hpN.isUnit hpM.isUnit hnN hnM
  rw [add_sub_add_left_eq_sub, norm_sub_rev N M] at hd
  rw [he]
  calc
    _ ≤ ‖(D+N)⁻¹-(D+M)⁻¹‖ * ‖D‖ := l2_opNorm_mul _ _
    _ ≤ ((t+1)^2 * ‖M-N‖) * (1/(t-1)) :=
      mul_le_mul hd hD (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- At fixed t>1 the Lipschitz constant depends only on the threshold. -/
theorem bulkDysonRowTerm_lipschitz {t : ℝ} (ht : 1 < t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {M N : Two}, M.PosSemidef → N.PosSemidef →
      ‖bulkDysonRowTerm t M - bulkDysonRowTerm t N‖ ≤ L * ‖M-N‖ :=
  ⟨(t+1)^2/(t-1), div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le),
    fun {_ _} hM hN ↦ bulkDysonRowTerm_lipschitz_explicit ht hM hN⟩

end Papers.arxiv_2612_50207.SphericalDesign
