/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.AncillaFactorSpectrum
public import Papers.arxiv_2611_30220.AncillaIntegralLimit

/-! The large-ancilla purity limit of Corollary 26. -/
public section
noncomputable section
open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators Kronecker ComplexOrder MatrixOrder
namespace Papers.arxiv_2611_30220.AncillaLimit
open Representations ConditionalContinuity

private theorem tensor_subentropy_representation {D : Type*} [Fintype D] [DecidableEq D]
    (S : Matrix D D ℂ) (hS : S.PosSemidef) (ht : S.trace = 1) (k : ℕ) :
    let M := S ⊗ₖ uniformMatrix (Fin (k + 1))
    IntegrableOn (determinantIntegrand M) (Ioi 0) ∧
      matrixSubentropy M = ∫ t in Ioi (0 : ℝ), determinantIntegrand M t := by
  obtain ⟨hν, htν⟩ := uniformMatrix_density (Fin (k + 1))
  apply reciprocal_determinant_integral _ (hS.kronecker hν)
  rw [Matrix.trace_kronecker, ht, htν, one_mul]

/-- For any two density matrices, even of different dimensions, tensoring both with I/K
identifies their scaled subentropy difference in the limit with half the purity difference. -/
theorem replicated_state_difference_tendsto {D E : Type*} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] (R : Matrix D D ℂ) (A : Matrix E E ℂ)
    (hR : R.PosSemidef) (hA : A.PosSemidef) (htR : R.trace = 1) (htA : A.trace = 1) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      (matrixSubentropy (R ⊗ₖ uniformMatrix (Fin (k + 1))) -
       matrixSubentropy (A ⊗ₖ uniformMatrix (Fin (k + 1))))) atTop
      (𝓝 (((A * A).trace.re - (R * R).trace.re) / 2)) := by
  let w := hA.isHermitian.eigenvalues
  let v := hR.isHermitian.eigenvalues
  have h := replicated_difference_integral_tendsto w v
    hA.eigenvalues_nonneg hR.eigenvalues_nonneg
    (spectral_prob hA htA).2 (spectral_prob hR htR).2
  change Tendsto _ atTop (𝓝 (((∑ i, hA.isHermitian.eigenvalues i ^ 2) -
    ∑ i, hR.isHermitian.eigenvalues i ^ 2) / 2)) at h
  rw [sum_eigenvalues_sq_eq_purity A hA, sum_eigenvalues_sq_eq_purity R hR] at h
  apply h.congr' (.of_forall fun k ↦ ?_)
  have hRI := tensor_subentropy_representation R hR htR k
  have hAI := tensor_subentropy_representation A hA htA k
  rw [hRI.2, hAI.2, ← integral_sub hRI.1 hAI.1, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [determinantIntegrand_replicated (R) hR k t,
    determinantIntegrand_replicated (A) hA k t]
  dsimp only [w, v]
  ring

end Papers.arxiv_2611_30220.AncillaLimit
