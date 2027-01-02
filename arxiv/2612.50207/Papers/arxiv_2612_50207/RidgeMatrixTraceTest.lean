/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.LimitingRidgeEdgeMass
import Mathlib.Tactic

/-! # Matrix trace tests of the selected ridge modes -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix SphericalDesign
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Evaluate a scalar test function at each selected ridge root and sum the corresponding
score covariance matrices, with the test values as weights and divisor `n`. -/
noncomputable def ridgeMatrixTraceTest (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (f : ℝ → ℝ) : Two :=
  (n:ℝ)⁻¹ • ∑ i, f (selectedRidgeRoot x y i S) • edgeModeWeight S (selectedRidgeDirection x y i S)

/-- The trace of the matrix test is the scalar test against the empirical trace measure. -/
theorem trace_ridgeMatrixTraceTest (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ) (f : ℝ →ᵇ ℝ) :
    (ridgeMatrixTraceTest n S x y f).trace = ridgeEdgeTraceTest n S x y f := by
  simp only [ridgeMatrixTraceTest,ridgeEdgeTraceTest,trace_smul,trace_sum,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Changing the test by at most `b` on the selected roots changes the matrix test by at most
`(p+q)b/n` in operator norm. Repeated roots are counted with multiplicity. -/
theorem ridgeMatrixTraceTest_norm_sub_le (n : ℕ) (S : Matrix I I ℝ) (x y : ℝ)
    (hS : S.PosSemidef) (hx : 0 < x) (hy : 0 < y) (f g : ℝ → ℝ) (b : ℝ)
    (hfg : ∀ i, |f (selectedRidgeRoot x y i S) - g (selectedRidgeRoot x y i S)| ≤ b) :
    ‖ridgeMatrixTraceTest n S x y f - ridgeMatrixTraceTest n S x y g‖ ≤
      ((p+q:ℕ):ℝ) / n * b := by
  classical
  obtain ⟨F,_,hF⟩ := selectedRidgeBasis_spec S hS hx hy
  let V := fun i ↦ edgeModeWeight S (selectedRidgeDirection x y i S)
  let w := fun i ↦ f (selectedRidgeRoot x y i S) - g (selectedRidgeRoot x y i S)
  have hV (i) : ‖V i‖ ≤ 1 := by
    have h := ordered_edgeModeWeight_bounds hS hx.le hy.le F i
    simp only [hF] at h
    simpa [V] using norm_weighted_modes_le ({i} : Finset _) V (fun _ ↦ 1)
      (by simpa [V] using h.1) (by simpa [V] using h.2) (by simp)
  have hsum : ‖∑ i, w i • V i‖ ≤ ((p+q:ℕ):ℝ) * b := calc
    _ ≤ ∑ i, ‖w i • V i‖ := norm_sum_le ..
    _ ≤ ∑ _ : Fin (Fintype.card I), b := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hV i)).trans (hfg i)
    _ = _ := by simp
  unfold ridgeMatrixTraceTest
  rw [← smul_sub,← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end Papers.arxiv_2612_50207
