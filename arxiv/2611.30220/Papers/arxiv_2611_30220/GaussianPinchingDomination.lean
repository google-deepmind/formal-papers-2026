/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OrthogonalPinching
public import Papers.arxiv_2611_30220.GaussianSignBound

/-! The pointwise pinching inequality for a positive semidefinite quadratic form. -/
public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.GaussianPinching
open Papers.arxiv_2611_30220.Representations
open Papers.arxiv_2611_30220.Pinching
open Papers.arxiv_2611_30220.ConditionalContinuity

variable {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]

theorem quadratic_nonneg {A : Matrix D D ℂ} (hA : A.PosSemidef) (g : V D) :
    0 ≤ quadraticForm A g := by
  rw [quadraticForm_sqrt_norm hA]
  exact sq_nonneg _

theorem pinch_posSemidef (R : Resolution X D) (A : Matrix D D ℂ) (hA : A.PosSemidef) :
    (pinch R A).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro x _
  simpa only [(R.hermitian x).eq] using hA.mul_mul_conjTranspose_same (R.P x)

theorem pinch_trace (R : Resolution X D) (A : Matrix D D ℂ) :
    (pinch R A).trace = A.trace := by
  simp only [pinch, Matrix.trace_sum]
  calc
    _ = ∑ x, ((R.P x) * A).trace := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, R.idempotent]
    _ = _ := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, R.complete, Matrix.one_mul]

/-- For a positive form the sum of its projected components dominates the original
form up to the number of projections, also when the form has a kernel. -/
theorem quadratic_le_card_pinch (R : Resolution X D) (A : Matrix D D ℂ)
    (hA : A.PosSemidef) (g : V D) :
    quadraticForm A g ≤ (Fintype.card X : ℝ) * quadraticForm (pinch R A) g := by
  classical
  let v (x : X) := (CFC.sqrt A).toEuclideanLin ((R.P x).toEuclideanLin g)
  have hsum : ∑ x, v x = (CFC.sqrt A).toEuclideanLin g := by
    dsimp only [v]
    rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, R.complete]
    simp [Matrix.toLpLin_one]
  have hpin : quadraticForm (pinch R A) g = ∑ x, ‖v x‖ ^ 2 := by
    unfold pinch quadraticForm
    rw [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr (R.hermitian x)
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    change (inner ℂ g ((R.P x).toEuclideanLin (A.toEuclideanLin ((R.P x).toEuclideanLin g)))).re = _
    rw [← hs]
    exact quadraticForm_sqrt_norm hA _
  rw [quadraticForm_sqrt_norm hA, ← hsum, hpin]
  calc
    _ ≤ (∑ x, ‖v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := fun _ : X ↦ (1 : ℝ))
        (g := fun x ↦ ‖v x‖))

end Papers.arxiv_2611_30220.GaussianPinching
