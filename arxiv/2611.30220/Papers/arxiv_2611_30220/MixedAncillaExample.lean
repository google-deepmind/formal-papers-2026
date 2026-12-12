/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.UniformProductSpectrum
public import Papers.arxiv_2611_30220.UniformAncillaCorollary
public import Papers.arxiv_2611_30220.UniformErrorEndpoint
import Papers.arxiv_2611_30220.MixedQubitDistance

/-! The fair binary example with an independent maximally mixed ancilla, Section 6.3. -/

public section
noncomputable section
namespace Papers.arxiv_2611_30220.AncillaExamples
open Matrix Measurement ConditionalContinuity Ancilla AncillaLimit ClassicalCurve Pinching
open Representations Set
open scoped BigOperators MatrixOrder ComplexOrder Kronecker

/-- Both labels have prior probability one half. -/
@[expose] def fairBinaryPrior (_ : Fin 2) : ℝ := 1 / 2

/-- The uniform binary prior belongs to the probability simplex. -/
theorem fair_mem : fairBinaryPrior ∈ Set.range (simplexCoordinates (Fin 2)) := by
  apply mem_simplexWeights.mpr
  constructor
  · intro i; norm_num [fairBinaryPrior]
  · norm_num [fairBinaryPrior, Fin.sum_univ_two]

variable (D : Type*) [Fintype D] [DecidableEq D] [Nonempty D]

/-- Prior-weighted blocks with the same maximally mixed signal for both labels. -/
@[expose] def mixedBlocks := signalBlocks fairBinaryPrior (fun _ ↦ uniformMatrix D)

omit [Nonempty D] in
private theorem sum_mixed : ∑ i, mixedBlocks D i = uniformMatrix D := by
  simp only [mixedBlocks, signalBlocks, ← Finset.sum_smul,
    (mem_simplexWeights.mp fair_mem).2, one_smul]

/-- Conditional subentropy computed from the joint state of the ensemble. -/
@[expose] def mixedBinaryConditional := conditionalQ (mixedBlocks D)

omit [Nonempty D] in
private theorem mixed_eq_calibrated :
    mixedBinaryConditional D = calibratedSubentropy (uniformMatrix D) fairBinaryPrior := by
  have hj : jointState (mixedBlocks D) =
      (diagonal (fun i ↦ (fairBinaryPrior i : ℂ))) ⊗ₖ uniformMatrix D := by
    ext ⟨i,b⟩ ⟨j,c⟩
    by_cases hij : i = j
    · subst j
      simp [jointState, mixedBlocks, signalBlocks, kroneckerMap_apply, Complex.real_smul]
    · simp [jointState, hij, kroneckerMap_apply]
  rw [mixedBinaryConditional, conditionalQ, hj, sum_mixed, calibratedSubentropy]

/-- Tensoring identical pure signals with the maximally mixed ancilla gives this value. -/
theorem mixedBinary_common_pure_extension {B : Type*} [Fintype B] [DecidableEq B]
    (v : B → ℂ) (hv : amplitude v v = 1) :
    conditionalQ (fun i ↦ (fairBinaryPrior i • projector v) ⊗ₖ uniformMatrix D) =
      mixedBinaryConditional D := by
  rw [mixed_eq_calibrated,
    conditional_product_identical_pure _ (uniformMatrix_density _).1 _ fair_mem v hv]

/-- Exact conditional value at every positive ancillary dimension. -/
theorem mixedBinary_conditional_eq_harmonic :
    mixedBinaryConditional D =
      Real.log 2 - (harmonic (2 * Fintype.card D) : ℝ) + (harmonic (Fintype.card D) : ℝ) := by
  rw [mixed_eq_calibrated, maximallyMixed_calibratedSubentropy_eq_classical]
  have h (z : D × Fin 2) : fairBinaryPrior z.2 * (1 / (Fintype.card D : ℝ)) =
      1 / (Fintype.card (D × Fin 2) : ℝ) := by
    simp [fairBinaryPrior, Fintype.card_prod, mul_comm]
  simp_rw [h]
  rw [classical_subentropy_uniform Fintype.card_pos, classical_subentropy_uniform Fintype.card_pos]
  have hd : (Fintype.card D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card D) 2,
    Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hd]
  ring

/-- The guesser succeeds with probability one half for every positive dimension. -/
theorem mixedBinary_error : 1 - guessingProbability (mixedBlocks D) = 1 / 2 := by
  have h := guessing_identical fairBinaryPrior _ (uniformMatrix_density D).1
    (uniformMatrix_density D).2 0 (fun _ ↦ le_rfl)
  change 1 - guessingProbability (signalBlocks _ _) = _
  rw [h]
  norm_num [fairBinaryPrior]

omit [Nonempty D] in
/-- Every outcome with positive mass leaves the binary posterior uniform. -/
theorem mixedBinary_posterior (F : Matrix D D ℂ) (h : 0 < outcome (mixedBlocks D) F) :
    posterior (mixedBlocks D) F = fairBinaryPrior := by
  funext i
  have he : outcome (mixedBlocks D) F = (F * uniformMatrix D).trace.re := by rw [outcome, sum_mixed]
  rw [posterior, mixedBlocks, signalBlocks, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]
  change (fairBinaryPrior i * _) / outcome (mixedBlocks D) F = _
  rw [he]
  exact mul_div_cancel_right₀ _ (he ▸ h.ne')

private theorem fairBinary_subentropy :
    classicalSubentropy fairBinaryPrior = Real.log 2 - 1 / 2 := by
  have h := classical_subentropy_uniform (ι := Fin 2) Fintype.card_pos
  norm_num [harmonic_succ, harmonic_zero] at h
  change classicalSubentropy (fun _ : Fin 2 ↦ 1 / 2) = _
  linarith

/-- Every finite POVM has the same posterior average. -/
theorem mixedBinary_posterior_average {Y : Type*} [Fintype Y] (F : Y → Matrix D D ℂ)
    (hF : QuantumCounterexample.IsPOVM F) :
    posteriorAverage (mixedBlocks D) F = Real.log 2 - 1 / 2 := by
  classical
  let q := fun y ↦ outcome (mixedBlocks D) (F y)
  have ht : (∑ i, mixedBlocks D i).trace = 1 := by rw [sum_mixed, (uniformMatrix_density _).2]
  have hs := sum_outcomes (mixedBlocks D) ht F hF
  have hq (y) : 0 ≤ q y := by
    rw [show q y = (F y * uniformMatrix D).trace.re by simp only [q, outcome, sum_mixed]]
    exact MixedQubit.trace_pair_nonneg (hF.1 y) (uniformMatrix_density _).1
  let c := Real.log 2 - 1 / 2
  change (∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), _) = c
  calc
    _ = ∑ y ∈ Finset.univ.filter (fun y ↦ 0 < q y), q y * c := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [mixedBinary_posterior D (F y) (Finset.mem_filter.mp hy).2, fairBinary_subentropy]
    _ = ∑ y, q y * c := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hout
      have hz : q y = 0 := le_antisymm
        (le_of_not_gt fun h ↦ hout (Finset.mem_filter.mpr ⟨hy,h⟩)) (hq y)
      rw [hz, zero_mul]
    _ = c := by rw [← Finset.sum_mul, show ∑ y, q y = 1 from hs, one_mul]

/-- In dimension two the conditional value is strictly below the posterior average. -/
theorem mixedBinary_qubit_gap :
    mixedBinaryConditional (Fin 2) = Real.log 2 - 7 / 12 ∧
      mixedBinaryConditional (Fin 2) < Real.log 2 - 1 / 2 := by
  rw [mixedBinary_conditional_eq_harmonic]
  norm_num [harmonic_succ, harmonic_zero]
  constructor <;> linarith

end Papers.arxiv_2611_30220.AncillaExamples
