/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OptimalPosterior

/-!
# Guessing from the second coordinate of a joint law

The coordinate measurement of a diagonal ensemble reads the second label. This is
the measurement used on a maximal coupling in the proof of Theorem 13.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Continuity

open Matrix Set Representations ClassicalCurve Measurement
open scoped BigOperators ComplexOrder MatrixOrder

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Guessing the observed coordinate succeeds with the diagonal mass of the joint law. -/
theorem classical_joint_guessing (m : ℕ) (hn : Fintype.card X = m + 2)
    (p q : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X)) (J : X → X → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hr : ∀ i, ∑ j, J i j = p i) (hc : ∀ j, ∑ i, J i j = q j) :
    let gap := classicalSubentropy (fun u : X × X ↦ J u.1 u.2) - classicalSubentropy q
    0 ≤ gap ∧ gap ≤ phi m (1 - ∑ i, J i i) := by
  classical
  have hsumP := (mem_simplexWeights.mp hp).2
  let A i := diagonal (fun j ↦ (J i j : ℂ))
  let F (i : X) := diagonal (fun j ↦ if j = i then (1 : ℂ) else 0)
  have hA i : (A i).PosSemidef := PosSemidef.diagonal fun j ↦ by
    simpa [Complex.le_def] using hJ i j
  have ht : (∑ i, A i).trace = 1 := by
    simp only [A, Matrix.trace_sum, trace_diagonal, ← Complex.ofReal_sum, hr, hsumP,
      Complex.ofReal_one]
  have hF : QuantumCounterexample.IsPOVM F := by
    constructor
    · intro i
      apply PosSemidef.diagonal
      intro j
      by_cases h : j = i <;> simp [h]
    · ext i j
      by_cases h : i = j
      · subst j
        simp [F, Matrix.sum_apply]
      · simp [F, h, Matrix.sum_apply]
  have hsum : ∑ i, A i = diagonal (fun j ↦ (q j : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [A, h, Matrix.sum_apply, ← Complex.ofReal_sum, hc]
  have hjoint : jointState A = diagonal (fun u : X × X ↦ (J u.1 u.2 : ℂ)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i = k <;> by_cases g : j = l <;> simp [jointState, A, h, g]
  have gap : conditionalQ A = classicalSubentropy (fun u : X × X ↦ J u.1 u.2) -
      classicalSubentropy q := by rw [conditionalQ, hjoint, hsum]; rfl
  have mass i j : ((F i) * A j).trace.re = J j i := by
    simp [F, A, diagonal_mul_diagonal, trace_diagonal, ite_mul]
  have ho i : outcome A (F i) = q i := by
    simp [outcome, hsum, F, diagonal_mul_diagonal, trace_diagonal, ite_mul]
  have hq : (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 :=
    ⟨fun j ↦ hc j ▸ Finset.sum_nonneg fun i _ ↦ hJ i j,
      by simp_rw [← hc]; rw [Finset.sum_comm]; simpa only [hr] using hsumP⟩
  let S := Finset.univ.filter (fun i ↦ 0 < q i)
  have hw : ∑ i ∈ S, q i = 1 :=
    (Finset.sum_filter_of_ne (fun i _ hi ↦ lt_of_le_of_ne (hq.1 i) (Ne.symm hi))).trans hq.2
  have hb i (hi : i ∈ S) : posterior A (F i) ∈ Set.range (simplexCoordinates X) := by
    apply mem_simplexWeights.mpr
    have hpos : 0 < outcome A (F i) := (ho i).symm ▸ (Finset.mem_filter.mp hi).2
    rw [← posterior_effect A hA]
    exact Quadratic.labelPosterior_probability _
      ((hF.1 i).conjTranspose_mul_mul_same (Quadratic.rowRoot A))
      ((mass_effect A hA _).symm ▸ hpos)
  have err : (∑ i ∈ S, q i * (1 - posterior A (F i) i)) = 1 - ∑ i, J i i := by
    have h := posterior_decision_error_eq A hA ht F hF id
    simpa only [posteriorDecisionError, ho, id_eq, mass, S] using h
  have hcomp := (measurement_comparison A hA ht F hF).1
  rw [← gap]
  refine ⟨hcomp.1, hcomp.2.trans ?_⟩
  unfold posteriorAverage
  simp_rw [ho]
  rw [← err]
  calc
    _ ≤ ∑ i ∈ S, q i * phi m (1 - posterior A (F i) i) :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (classical_coordinate_bound_finite m hn _ (hb i hi) i) (hq.1 i)
    _ ≤ _ := (phi_concave m).le_map_sum (fun i _ ↦ hq.1 i) hw fun i hi ↦ by
      have h := mem_simplexWeights.mp (hb i hi)
      refine ⟨sub_nonneg.mpr ?_, by linarith [h.1 i]⟩
      rw [← h.2]
      exact Finset.single_le_sum (fun j _ ↦ h.1 j) (Finset.mem_univ i)

end Papers.arxiv_2611_30220.Continuity
