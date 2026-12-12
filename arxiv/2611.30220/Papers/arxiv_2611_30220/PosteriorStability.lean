/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.PermutationVariance
public import Papers.arxiv_2611_30220.OptimalPosterior

/-!
# Proposition 12. Quantitative posterior stability

Lemma 11 controls the variance under tail permutations. Proposition 6 bounds the average
posterior subentropy below by the original conditional subentropy. Adapted from the
author's Lean companion to arXiv:2611.30220v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.PosteriorStability

open Matrix Representations ClassicalCurve StrongConcavity Measurement Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {X B Y : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype Y]

open scoped Classical in
/-- Mean squared Euclidean distance to the selected extremal vector at the common error `e`. -/
@[expose] def posteriorDeviation (m : ℕ) (A : X → Matrix B B ℂ) (F : Y → Matrix B B ℂ)
    (selected : Y → X) (e : ℝ) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < outcome A (F y)),
    outcome A (F y) * energy (posterior A (F y) - target m (selected y) e)

private theorem inverse_variance_coefficient {n : ℕ} (hn : 2 ≤ n) :
    (mu n / 2)⁻¹ = 6 - 4 / (n : ℝ) := by
  have h : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : (n : ℝ) ≠ 0 := by linarith
  have h₂ : 3 * (n : ℝ) - 2 ≠ 0 := by linarith
  unfold mu
  field_simp
  ring

/-- The stability estimate for any selected labels, evaluated at their own mean error. -/
theorem measurement_posterior_stability (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) (selected : Y → X) :
    let e := posteriorDecisionError A F selected
    let gap := phi m e - conditionalQ A
    posteriorDeviation m A F selected e ≤ (6 - 4 / (Fintype.card X : ℝ)) * gap ∧
      (6 - 4 / (Fintype.card X : ℝ)) * gap ≤ 6 * gap := by
  classical
  let q y := outcome A (F y)
  let b y := posterior A (F y)
  let S := Finset.univ.filter (fun y ↦ 0 < q y)
  let e := posteriorDecisionError A F selected
  let gap := phi m e - conditionalQ A
  let V := posteriorDeviation m A F selected e
  have hG y := (hF.1 y).conjTranspose_mul_mul_same (rowRoot A)
  have hq y : 0 ≤ q y := by
    rw [show q y = mass (effectGram A (F y)) from (mass_effect A hA _).symm]
    exact mass_nonneg _ (hG y)
  have hsum : ∑ y : S, q y = 1 := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_filter_of_ne (fun y _ hy ↦ lt_of_le_of_ne (hq y) (Ne.symm hy))).trans
      (sum_outcomes A ht F hF)
  have hpost (y : S) : b y ∈ Set.range (simplexCoordinates X) := by
    change posterior A (F y) ∈ Set.range (simplexCoordinates X)
    rw [← posterior_effect A hA]
    apply mem_simplexWeights.mpr
    exact labelPosterior_probability _ (hG y) ((mass_effect A hA _).symm ▸
      (show 0 < outcome A (F y) from (Finset.mem_filter.mp y.property).2))
  have herr : ∑ y : S, q y * (1 - b y (selected y)) = e :=
    S.sum_coe_sort (fun y ↦ q y * (1 - b y (selected y)))
  have h := classical_posterior_stability m hn (fun y : S ↦ q y) (fun y ↦ hq y) hsum
    (fun y : S ↦ b y) hpost (fun y : S ↦ selected y) e herr
  rw [S.sum_coe_sort (fun y ↦ q y * energy (b y - target m (selected y) e)),
    S.sum_coe_sort (fun y ↦ q y * classicalSubentropy (b y))] at h
  have hgap : mu (Fintype.card X) / 2 * V ≤ gap :=
    h.trans (sub_le_sub_left (measurement_comparison A hA ht F hF).1.2 _)
  have hd : 2 ≤ Fintype.card X := by omega
  have hk : 0 < mu (Fintype.card X) / 2 := by linarith [variance_coefficient_ge_sixth hd]
  have hV : 0 ≤ V := Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hq y) (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)
  have hg : 0 ≤ gap := (mul_nonneg hk.le hV).trans hgap
  constructor
  · rw [← inverse_variance_coefficient hd, inv_mul_eq_div]
    exact (le_div_iff₀ hk).mpr ((mul_comm _ _).trans_le hgap)
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hg

/-- Proposition 12. An arbitrary MAP choice at every positive-mass outcome obeys the two
stability bounds. If any decoding of this POVM attains the optimum, the same estimates
hold at the optimal error for every such MAP choice. -/
theorem proposition_twelve (m : ℕ) (hn : Fintype.card X = m + 2)
    (A : X → Matrix B B ℂ) (hA : ∀ x, (A x).PosSemidef) (ht : (∑ x, A x).trace = 1)
    (F : Y → Matrix B B ℂ) (hF : QuantumCounterexample.IsPOVM F) (selected : Y → X)
    (hMAP : ∀ y, 0 < outcome A (F y) → ∀ x, posterior A (F y) x ≤ posterior A (F y) (selected y)) :
    let eM := posteriorDecisionError A F selected
    let gap (u : ℝ) := phi m u - conditionalQ A
    let c := 6 - 4 / (Fintype.card X : ℝ)
    (posteriorDeviation m A F selected eM ≤ c * gap eM ∧ c * gap eM ≤ 6 * gap eM) ∧
      ((∃ g : Y → X, ∑ y, (F y * A (g y)).trace.re = guessingProbability A) →
        let e := 1 - guessingProbability A
        eM = e ∧ posteriorDeviation m A F selected e ≤ c * gap e ∧ c * gap e ≤ 6 * gap e) := by
  have h := measurement_posterior_stability m hn A hA ht F hF selected
  refine ⟨h, ?_⟩
  rintro ⟨g, hg⟩
  have hle : posteriorDecisionError A F selected ≤ posteriorDecisionError A F g := by
    apply Finset.sum_le_sum
    intro y hy
    have hpos := (Finset.mem_filter.mp hy).2
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hMAP y hpos (g y)) 1) hpos.le
  have he : posteriorDecisionError A F selected = 1 - guessingProbability A := by
    apply le_antisymm
    · exact hle.trans_eq ((posterior_decision_error_eq A hA ht F hF g).trans (congrArg (1 - ·) hg))
    · rw [posterior_decision_error_eq A hA ht F hF selected]
      exact sub_le_sub_left (decoded_le_guessing A F hF selected) 1
  exact ⟨he, he ▸ h⟩

end Papers.arxiv_2611_30220.PosteriorStability
