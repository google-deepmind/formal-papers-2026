/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PosteriorErrorCurve

/-!
# The optimal POVM and its posterior MAP error

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix MeasureTheory Set Representations ClassicalCurve Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B]

/-- Coarse-graining the effects by any decision rule gives a label-indexed guessing POVM. -/
theorem decoded_le_guessing {Y : Type*} [Fintype Y] (A : X → Matrix B B ℂ)
    (M : Y → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M) (g : Y → X) :
    ∑ y, (M y * A (g y)).trace.re ≤ guessingProbability A := by
  classical
  let E (a : X) := ∑ y ∈ Finset.univ.filter (fun i ↦ g i = a), M y
  have hs : ∑ a, E a = 1 := (Finset.sum_fiberwise Finset.univ g M).trans hM.2
  have hp a : (E a).PosSemidef := Matrix.posSemidef_sum _ (fun y _ ↦ hM.1 y)
  have he : success A E = ∑ y, (M y * A (g y)).trace.re := by
    unfold success
    rw [← Finset.sum_fiberwise Finset.univ g (fun y ↦ (M y * A (g y)).trace.re)]
    apply Finset.sum_congr rfl
    intro a _
    simp only [E, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y hy
    rw [(Finset.mem_filter.mp hy).2]
  exact he ▸ success_le_guessing A E ⟨hp, hs⟩

/-- Every optimal labelled POVM selects a most likely label at each positive-mass outcome. -/
theorem optimal_selects_max (A M : X → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M)
    (hopt : success A M = guessingProbability A) (y : X) (hy : 0 < outcome A (M y)) :
    ∀ j, posterior A (M y) j ≤ posterior A (M y) y := by
  classical
  have : Nonempty X := ⟨y⟩
  have hmax i := Finset.exists_max_image Finset.univ (fun j : X ↦ (M i * A j).trace.re)
    Finset.univ_nonempty
  choose g _ hg using hmax
  have hle i (_ : i ∈ Finset.univ) := hg i i (Finset.mem_univ i)
  have he : ∑ i, (M i * A i).trace.re = ∑ i, (M i * A (g i)).trace.re :=
    le_antisymm (Finset.sum_le_sum hle) ((decoded_le_guessing A M hM g).trans_eq hopt.symm)
  have hdiag := (Finset.sum_eq_sum_iff_of_le hle).mp he y (Finset.mem_univ y)
  intro j
  exact div_le_div_of_nonneg_right ((hg y j (Finset.mem_univ j)).trans_eq hdiag.symm) hy.le

open scoped Classical in
/-- Average error of a decision rule over outcomes with positive Born probability. -/
@[expose] def posteriorDecisionError {Y : Type*} [Fintype Y] (A : X → Matrix B B ℂ)
    (M : Y → Matrix B B ℂ) (g : Y → X) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (M y)),
    outcome A (M y) * (1 - posterior A (M y) (g y))

/-- Posterior averaging gives one minus the success probability of the same decision rule. -/
theorem posterior_decision_error_eq {Y : Type*} [Fintype Y] (A : X → Matrix B B ℂ)
    (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (M : Y → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M) (g : Y → X) :
    posteriorDecisionError A M g = 1 - ∑ y, (M y * A (g y)).trace.re := by
  classical
  let q y := outcome A (M y)
  let a y := (M y * A (g y)).trace.re
  have ha y : 0 ≤ a y := by
    change 0 ≤ (M y * A (g y)).trace.re
    rw [← labelMass_effectGram A hA (M y) (g y)]
    exact labelMass_nonneg _ ((hM.1 y).conjTranspose_mul_mul_same (rowRoot A)) (g y)
  have hle y : a y ≤ q y := diagonal_le_outcome A hA _ (hM.1 y) (g y)
  calc
    _ = ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), (q y - a y) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hpos := (Finset.mem_filter.mp hy).2
      change q y * (1 - a y / q y) = q y - a y
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (show q y ≠ 0 from hpos.ne')]
    _ = ∑ y, (q y - a y) := by
      apply Finset.sum_filter_of_ne
      intro y _ h
      by_contra! hn
      exact h (sub_eq_zero.mpr (le_antisymm (hn.trans (ha y)) (hle y)))
    _ = _ := by rw [Finset.sum_sub_distrib, show ∑ y, q y = 1 from sum_outcomes A ht M hM]

open scoped Classical in
theorem optimal_posterior_error (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef)
    (ht : (∑ x, A x).trace = 1) (M : X → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M)
    (hopt : success A M = guessingProbability A) :
    (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (M y)),
      outcome A (M y) * mapError (posterior A (M y))) = 1 - guessingProbability A := by
  calc
    _ = posteriorDecisionError A M id := by
      apply Finset.sum_congr rfl
      intro y hy
      have hmax : IsGreatest (range (posterior A (M y))) (posterior A (M y) y) := by
        refine ⟨⟨y, rfl⟩, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact optimal_selects_max A M hM hopt y (Finset.mem_filter.mp hy).2 j
      rw [mapError, hmax.csSup_eq]
      rfl
    _ = _ := (posterior_decision_error_eq A hA ht M hM id).trans (congrArg (1 - ·) hopt)

variable [DecidableEq X]

/-- The nonlinear bound factors through the posterior average of each optimal POVM. -/
theorem optimal_povm_guessing_bound (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (M : X → Matrix B B ℂ) (hM : QuantumCounterexample.IsPOVM M)
    (hopt : success A M = guessingProbability A) :
    (0 ≤ conditionalQ A ∧ conditionalQ A ≤ posteriorAverage A M) ∧
      posteriorAverage A M ≤ phi m (1 - guessingProbability A) := by
  have h := measurement_posterior_error_bound m hn A hA ht M hM
  rw [optimal_posterior_error A hA ht M hM hopt] at h
  exact ⟨(measurement_comparison A hA ht M hM).1, h⟩

end Papers.arxiv_2611_30220.Measurement
