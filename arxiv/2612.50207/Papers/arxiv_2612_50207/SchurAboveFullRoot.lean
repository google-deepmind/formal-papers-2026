/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ContinuousFullRootLimit
public import Papers.arxiv_2612_50207.OutlierSchurSimpleZero
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # The signal Schur matrix above the limiting leading root -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix
open scoped MatrixOrder

/-- Above both the noise edge and the full leading root, the limiting Schur matrix is
positive definite for either sign of the correlation. -/
theorem outlierSignalSchur_posDef_of_fullRootLimit_lt {g k x y ρ t : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (htEdge : (candidateEdgeValues g k (x,y)).1 < t)
    (htRoot : fullRootLimit g k ρ (x,y) < t) :
    (outlierSignalSchur g k x y ρ t).PosDef := by
  by_cases h : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y))
  · exact exteriorSchur_posDef_of_le_critical hg hk hx hy h htEdge
  · obtain ⟨hw,hr⟩ := performanceCoordinate_outlier_spec (z := (x,y)) hg hk hx hy (lt_of_not_ge h)
    exact (outlier_schur_signs hg hk hx hy hw hr).2.2 t htRoot

/-- The limiting full leading root depends on the signal through its square. -/
theorem fullRootLimit_abs (g k ρ : ℝ) (p : ℝ × ℝ) :
    fullRootLimit g k |ρ| p = fullRootLimit g k ρ p := by
  simp only [fullRootLimit,performanceCoordinate,sq_abs]

/-- A lower bound by a scalar multiple of the identity transfers from the absolute
correlation to either sign by reflecting the second signal coordinate. -/
theorem outlierSignalSchur_lower_of_abs {g k x y ρ t a : ℝ}
    (h : a • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ outlierSignalSchur g k x y |ρ| t) :
    a • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ outlierSignalSchur g k x y ρ t := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · simpa only [abs_of_nonneg hρ] using h
  rw [abs_of_neg hρ,Matrix.le_iff] at h
  rw [Matrix.le_iff]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,-1]
  have hJ : Jᴴ * (outlierSignalSchur g k x y (-ρ) t - a • 1) * J =
      outlierSignalSchur g k x y ρ t - a • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, outlierSignalSchur, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, neg_div]
  exact hJ ▸ h.conjTranspose_mul_mul_same J

end Papers.arxiv_2612_50207.SphericalDesign
