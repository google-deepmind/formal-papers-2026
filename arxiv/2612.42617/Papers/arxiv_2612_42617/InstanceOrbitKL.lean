/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.InstanceOrbitGeometry

/-! # Gaussian information bounds for arbitrary testing axes

Both KL contributions are controlled by the same weighted sum of squared column
displacements. For a plane rotation the sum is exactly
`2 (1 - cos t) (wᵀΣw + vᵀΣv)`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2612_42617

variable {p : ℕ}

/-- Sum of squared column displacements from the identity, weighted by s. -/
noncomputable def rotationDisplacement (s : Fin p → ℝ) (U : Covariance p) : ℝ :=
  ∑ j, s j * ∑ i, ((U - 1) i j)^2

private theorem displacement_column_sq (U : Covariance p) (hU : U * Uᵀ = 1) (j : Fin p) :
    (∑ i, ((U - 1) i j)^2) = 2 * (1 - U j j) := by
  have hnorm := congrArg (fun A : Covariance p => A j j) (mul_eq_one_comm.mp hU)
  have hcol : (∑ i, (U i j)^2) = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, pow_two] using hnorm
  have h (i : Fin p) : ((U - 1) i j)^2 = (U i j)^2 + if i = j then 1-2*U j j else 0 := by
    by_cases hij : i = j
    · subst i; simp [sub_sq]; ring
    · simp [hij, Matrix.one_apply_ne hij]
  simp_rw [h]
  rw [Finset.sum_add_distrib, hcol]
  simp
  ring

theorem instancePlaneRotation_displacement (s w v : Fin p → ℝ) (t : ℝ)
    (hw : w ⬝ᵥ w = 1) (hv : v ⬝ᵥ v = 1) (ho : w ⬝ᵥ v = 0) :
    rotationDisplacement s (instancePlaneRotation w v t) =
      2*(1-Real.cos t) * ((∑ i, s i*(w i)^2) + ∑ i, s i*(v i)^2) := by
  unfold rotationDisplacement
  simp_rw [displacement_column_sq _ (instancePlaneRotation_orthogonal w v t hw hv ho)]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [instancePlaneRotation, vecMulVec_apply, smul_eq_mul]
  ring

/-- A diagonal entry contributes zero to the design trace difference. Off the diagonal,
replacing the inverse eigenvalue by the inverse measurement variance gives an upper bound. -/
theorem rotated_trace_le_displacement (s : Fin p → ℝ) {c : ℝ} (hc : 0 < c)
    (hs : ∀ i, c ≤ s i) (U : Covariance p) (hU : U * Uᵀ = 1) :
    ((diagonal s)⁻¹*(U*diagonal s*Uᵀ)).trace - (p : ℝ) ≤ rotationDisplacement s U / c := by
  rw [le_div_iff₀ hc, trace_rotated_diagonal (fun i => hc.trans_le (hs i)) hU]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hij : i = j
  · subst i
    simp only [div_self (hc.trans_le (hs j)).ne', sub_self, zero_mul]
    positivity [hc.trans_le (hs j)]
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
    have h := div_mul_cancel₀ (s j) (hc.trans_le (hs i)).ne'
    have hp : 0 ≤ s j / s i := div_nonneg (hc.trans_le (hs j)).le (hc.trans_le (hs i)).le
    have hle : (s j/s i-1)*c ≤ s j := by
      nlinarith only [h, hc, mul_nonneg hp (sub_nonneg.mpr (hs i))]
    simpa only [mul_right_comm _ ((U i j)^2) c] using
      (show (s j / s i - 1) * (U i j)^2 * c ≤ s j * (U i j)^2 by
        calc _ = ((s j / s i - 1)*c) * (U i j)^2 := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_right hle (sq_nonneg _))

/-- A common displacement bound for the response term, valid for every coefficient.
Cauchy–Schwarz is applied to each column of the rotation increment. -/
theorem rotated_response_le_displacement (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i)
    (U : Covariance p) (hU : U * Uᵀ = 1) (β : Feature p) :
    quadraticLoss (U * diagonal s * Uᵀ) (rotateFeature U β - β) ≤
      ‖β‖^2 * rotationDisplacement s U := by
  let x := (rotateFeature U β - β).ofLp
  have hback : Uᵀ *ᵥ x = -( (U - 1)ᵀ *ᵥ β.ofLp) := by
    simp [x, rotateFeature, Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU,
      Matrix.transpose_sub, Matrix.sub_mulVec]
  change x ⬝ᵥ ((U * diagonal s * Uᵀ) *ᵥ x) ≤ _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hback]
  rw [rotationDisplacement, Finset.mul_sum, dotProduct]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => β i) (fun i => (U-1) i j)
  rw [← EuclideanSpace.real_norm_sq_eq] at hcs
  rw [mulVec_diagonal]
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, transpose_apply]
  calc
    _ = s j * (∑ i, β i * (U-1) i j)^2 := by simp_rw [mul_comm ((U-1) _ j)]; ring
    _ ≤ _ := by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hcs (hs j)
/-- Joint design and conditional response KL at the testing angle. The rate depends on
the aspect fraction through `a`. No coordinate alignment of either axis is assumed. -/
theorem instancePlaneRotation_testingKL {n : ℕ} (s w v : Fin p → ℝ) (β : Feature p)
    {c a t : ℝ} (hc : 0 < c) (hs : ∀ i, c ≤ s i)
    (hw : w ⬝ᵥ w = 1) (hv : v ⬝ᵥ v = 1) (ho : w ⬝ᵥ v = 0)
    (hhead : c ≤ ∑ i, s i * (w i) ^ 2) (htail : (∑ i, s i * (v i) ^ 2) ≤ 2 * c)
    (ht : t ^ 2 = a * (c / ∑ i, s i * (w i) ^ 2))
    {τ : ℝ≥0} (hτ : 0 < τ) :
    let U := instancePlaneRotation w v t
    klDiv (gaussianRows n (U * diagonal s * Uᵀ) ⊗ₘ gaussianResponseKernel (rotateFeature U β) τ)
      (gaussianRows n (diagonal s) ⊗ₘ gaussianResponseKernel β τ) ≤
      ENNReal.ofReal (3/2 * n * a * (1 + c * ‖β‖^2 / (τ : ℝ))) := by
  intro U
  have hU := instancePlaneRotation_orthogonal w v t hw hv ho
  have hpos := hc.trans_le hhead
  have hscale : t^2 * (∑ i, s i*(w i)^2) = a*c := by rw [ht]; field_simp
  have ha : 0 ≤ a := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h hc, mul_nonneg (sq_nonneg t) hpos.le]
  have hsum : 0 ≤ (∑ i, s i*(w i)^2) + ∑ i, s i*(v i)^2 :=
    add_nonneg hpos.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc.trans_le (hs i)).le (sq_nonneg _))
  have hF : rotationDisplacement s U ≤ 3 * a*c := by
    rw [instancePlaneRotation_displacement s w v t hw hv ho]
    calc
      _ ≤ t^2 * ((∑ i, s i*(w i)^2) + ∑ i, s i*(v i)^2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]) hsum
      _ ≤ t^2 * (3 * ∑ i, s i*(w i)^2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = _ := by linarith only [hscale]
  have hdesign := (rotated_trace_le_displacement s hc hs U hU).trans
    ((div_le_iff₀ hc).mpr (show rotationDisplacement s U ≤ 3*a*c from hF))
  have hresp := (rotated_response_le_displacement s (fun i => (hc.trans_le (hs i)).le) U hU β).trans
    (mul_le_mul_of_nonneg_left hF (sq_nonneg _))
  have hvar : 0 < (τ : ℝ) := hτ
  rw [klDiv_gaussianExperiments_rotation (posDef_diagonal_iff.mpr fun i => hc.trans_le (hs i))
    hU _ _ hτ]
  have h₁ := mul_le_mul_of_nonneg_left hdesign (show 0 ≤ (n : ℝ)/2 by positivity)
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hresp (Nat.cast_nonneg n))
    (show 0 ≤ 2 * (τ : ℝ) by positivity)
  refine (add_le_add (ENNReal.ofReal_le_ofReal h₁) (ENNReal.ofReal_le_ofReal h₂)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Papers.arxiv_2612_42617
