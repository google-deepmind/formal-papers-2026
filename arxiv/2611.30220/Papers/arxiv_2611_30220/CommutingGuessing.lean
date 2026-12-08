/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OptimalPosterior

/-! Optimal discrimination of ensembles diagonal in a common basis, as used in Section 6.1. -/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.CommutingGuessing

open Matrix Measurement
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B]

/-- Trace pairing of a measurement effect with an unnormalized diagonal signal. -/
theorem diagonal_readout (T : B → ℝ) (M : Matrix B B ℂ) :
    (M * diagonal (fun i ↦ (T i : ℂ))).trace.re = ∑ i, (M i i).re * T i := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re]

/-- A label maximizing each column gives an optimal measurement in the common eigenbasis. -/
theorem basis_guessing_optimal [Nonempty X] (T : X → B → ℝ)
    (select : B → X) (best : ∀ i x, T x i ≤ T (select i) i) :
    guessingProbability (fun x ↦ diagonal (fun i ↦ (T x i : ℂ))) = ∑ i, T (select i) i := by
  classical
  let A := fun x ↦ diagonal (fun i ↦ (T x i : ℂ))
  let F (i : B) : Matrix B B ℂ := diagonal (fun j ↦ if j = i then 1 else 0)
  have hF (i : B) : (F i).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    by_cases h : j = i <;> simp [h]
  have hsum : ∑ i, F i = 1 := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [F, Matrix.sum_apply]
    · simp [F, Matrix.sum_apply, h]
  apply le_antisymm
  · obtain ⟨M, hM, hopt⟩ := exists_optimal (Classical.choice ‹Nonempty X›) A
    change guessingProbability A ≤ _
    rw [← hopt]
    simp only [success, A, diagonal_readout]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have hz (x : X) : 0 ≤ (M x i i).re := (RCLike.nonneg_iff.mp (hM.1 x).diag_nonneg).1
    have hone := congrArg (fun S : Matrix B B ℂ ↦ (S i i).re) hM.2
    simp only [Matrix.sum_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hone
    calc
      _ ≤ ∑ x, (M x i i).re * T (select i) i := Finset.sum_le_sum
        (fun x _ ↦ mul_le_mul_of_nonneg_left (best i x) (hz x))
      _ = T (select i) i := by rw [← Finset.sum_mul, hone, one_mul]
  · have h := decoded_le_guessing A F ⟨hF, hsum⟩ select
    simpa [A, diagonal_readout, F, apply_ite, ite_mul] using h

end Papers.arxiv_2611_30220.CommutingGuessing
