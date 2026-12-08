/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CalibratedCurve
public import Papers.arxiv_2611_30220.UniformDensity

/-! Classical product spectrum for a calibrated prior and a maximally mixed ancilla. -/
public section
noncomputable section
open Matrix
open scoped Kronecker

namespace Papers.arxiv_2611_30220.Ancilla
open Representations
open Papers.arxiv_2611_30220.ClassicalCurve
open ConditionalContinuity (uniformMatrix)

/-- In ancilla-first order the joint probabilities are p(x)/k and the marginal is uniform. -/
theorem maximallyMixed_calibratedSubentropy_eq_classical (C : Type*)
    [Fintype C] [DecidableEq C] {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) :
    calibratedSubentropy (uniformMatrix C) p =
      classicalSubentropy (fun z : C × X ↦ p z.2 * (1 / (Fintype.card C : ℝ))) -
        classicalSubentropy (fun _ : C ↦ 1 / (Fintype.card C : ℝ)) := by
  let w := fun _ : C ↦ 1 / (Fintype.card C : ℝ)
  let q := fun z : C × X ↦ p z.2 * w z.1
  have hU : uniformMatrix C = diagonal (fun j ↦ (w j : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [uniformMatrix, Matrix.diagonal, hij, w]
  unfold calibratedSubentropy
  rw [hU]
  change matrixSubentropy ((diagonal fun x ↦ (p x : ℂ)) ⊗ₖ (diagonal fun j ↦ (w j : ℂ))) -
      classicalSubentropy w = classicalSubentropy q - classicalSubentropy w
  congr 1
  rw [diagonal_kronecker_diagonal, ← classical_subentropy_reindex q (Equiv.prodComm X C)]
  change matrixSubentropy _ = matrixSubentropy (diagonal fun z : X × C ↦ ((p z.1 * w z.2 : ℝ) : ℂ))
  simp only [Complex.ofReal_mul]

end Papers.arxiv_2611_30220.Ancilla
