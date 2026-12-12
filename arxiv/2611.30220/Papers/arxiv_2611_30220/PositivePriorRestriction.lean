/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.CQContinuityTheorem
public import Papers.arxiv_2611_30220.SharpGuessingBound
import Papers.arxiv_2611_30220.MixedQubitDistance

/-! Restricting a finite CQ ensemble to its positive-prior labels, Section 3.3. -/

public section
noncomputable section

namespace Papers.arxiv_2611_30220.PositivePrior

open Matrix Set Measurement Pinching Representations ConditionalContinuity ClassicalCurve
open scoped MatrixOrder ComplexOrder

variable {X D : Type*} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- Labels with positive prior probability. -/
abbrev Support (p : X → ℝ) := {i : X // 0 < p i}

omit [DecidableEq X] in
theorem positive_prior_sum (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X)) :
    ∑ i : Support p, p i = 1 := by
  rw [mem_simplexWeights] at hp
  have h := Finset.sum_congr_set {x : X | 0 < p x} p (fun i ↦ p i)
    (fun _ _ ↦ rfl) (fun x hx ↦ le_antisymm (le_of_not_gt hx) (hp.1 x))
  exact h.symm.trans hp.2

/-- The zero blocks contribute a unit determinant and no mass to the average. -/
theorem conditional_on_positive_priors (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (S : X → Matrix D D ℂ) (hs : ∀ x, (S x).PosSemidef) :
    conditionalQ (signalBlocks p S) =
      conditionalQ (fun i : Support p ↦ signalBlocks p S i) := by
  rw [mem_simplexWeights] at hp
  let A := signalBlocks p S
  have ha (i) : (A i).PosSemidef := (hs i).smul (hp.1 i)
  have hz (x : X) (h : ¬0 < p x) : A x = 0 := by
    simp only [A, signalBlocks, le_antisymm (le_of_not_gt h) (hp.1 x), zero_smul]
  have hav : ∑ x, A x = ∑ i : Support p, A i :=
    Finset.sum_congr_set {x : X | 0 < p x} A (fun i ↦ A i) (fun _ _ ↦ rfl) hz
  rw [← blockConditionalQ_eq, ← blockConditionalQ_eq]
  change matrixSubentropy (blockDiagonal A) - matrixSubentropy (∑ x, A x) =
    matrixSubentropy (blockDiagonal (fun i : Support p ↦ A i)) - matrixSubentropy _
  rw [hav]
  congr 1
  unfold matrixSubentropy
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change t / (1 + t) - DeterminantComparison.reciprocalDet t⁻¹ (blockDiagonal A) = _
  rw [reciprocalDet_blockDiagonal A ha]
  change _ = t / (1 + t) - DeterminantComparison.reciprocalDet t⁻¹ _
  rw [reciprocalDet_blockDiagonal _ (fun i : Support p ↦ ha i)]
  congr 1
  apply Finset.prod_congr_set {x : X | 0 < p x} _ _ (fun _ _ ↦ rfl)
  intro i hi
  simp [hz i hi, DeterminantComparison.reciprocalDet]

omit [DecidableEq X] in
/-- Removing zero-prior labels preserves the optimal guessing probability. -/
theorem guessing_on_positive_priors (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (S : X → Matrix D D ℂ) (hs : ∀ x, (S x).PosSemidef) :
    guessingProbability (signalBlocks p S) =
      guessingProbability (fun i : Support p ↦ signalBlocks p S i) := by
  classical
  have hpNonneg := (mem_simplexWeights.mp hp).1
  let A := signalBlocks p S
  have ht := positive_prior_sum p hp
  have hex : Nonempty (Support p) := by
    by_contra h
    have : IsEmpty (Support p) := not_nonempty_iff.mp h
    simp at ht
  let y := Classical.choice hex
  let g (x : X) : Support p := if h : 0 < p x then ⟨x, h⟩ else y
  have hA (x : X) : (A x).PosSemidef := (hs x).smul (hpNonneg x)
  apply le_antisymm
  · obtain ⟨M, hM, he⟩ := exists_optimal y.val A
    rw [← he]
    apply le_trans _ (decoded_le_guessing (fun i : Support p ↦ A i) M hM g)
    apply Finset.sum_le_sum
    intro x _
    by_cases h : 0 < p x
    · simp [g, h]
    · have hz : A x = 0 := by simp [A, signalBlocks, le_antisymm (le_of_not_gt h) (hpNonneg x)]
      rw [hz, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
      exact MixedQubit.trace_pair_nonneg (hM.1 x) (hA (g x).val)
  · obtain ⟨M, hM, he⟩ := exists_optimal y (fun i : Support p ↦ A i)
    rw [← he]
    exact decoded_le_guessing A M hM Subtype.val

/-- The sharp error and inverse conclusions use the size of the positive support,
including the singleton case. -/
theorem sharp_guessing_on_positive_priors (p : X → ℝ) (hp : p ∈ Set.range (simplexCoordinates X))
    (S : X → Matrix D D ℂ) (hs : ∀ x, (S x).PosSemidef ∧ (S x).trace = 1) :
    let n := Fintype.card (Support p)
    let e := 1 - guessingProbability (signalBlocks p S)
    let q := conditionalQ (signalBlocks p S)
    (2 ≤ n → SharpGuessingConclusion (n - 2) (fun i : Support p ↦ p i)
      (fun i ↦ S i) e q) ∧ (n = 1 → e = 0 ∧ q = 0) := by
  dsimp only
  rw [guessing_on_positive_priors p hp S (fun i ↦ (hs i).1),
    conditional_on_positive_priors p hp S (fun i ↦ (hs i).1)]
  exact sharp_guessing_bound _ (mem_simplexWeights.mpr ⟨fun i ↦ i.2.le, positive_prior_sum p hp⟩)
    _ (fun i ↦ hs i)

end Papers.arxiv_2611_30220.PositivePrior
