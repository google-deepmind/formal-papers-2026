/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.QuadraticDiscrimination
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-!
# Quadratic and fidelity bounds on two identical signals

The two examples following Proposition 24 in Section 6.1 of arXiv:2611.30220v1.
The fidelity is squared, and the blocks supplied to Proposition 24 include the priors.
Adapted from the author's Lean companion.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Fidelity

open Matrix Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

variable {D : Type*} [Fintype D]

open scoped Classical in
/-- Squared fidelity, the square of the trace norm of the product of the positive square roots. -/
@[expose] def squaredFidelity (ρ σ : Matrix D D ℂ) : ℝ :=
  (CFC.abs (signalRoot ρ * signalRoot σ)).trace.re ^ 2

/-- Montanaro's two-label lower bound, with priors `p` and `1 - p`. -/
@[expose] def binaryMontanaro (p : ℝ) (ρ σ : Matrix D D ℂ) : ℝ :=
  p * (1 - p) * squaredFidelity ρ σ

/-- The two equal-prior blocks of a CQ ensemble with common signal state `ρ`. -/
@[expose] def fairPair (ρ : Matrix D D ℂ) (_ : Fin 2) : Matrix D D ℂ := (1 / 2 : ℝ) • ρ

open scoped Classical in
theorem self_fidelity (ρ : Matrix D D ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    squaredFidelity ρ ρ = 1 := by
  rw [squaredFidelity, signalRoot, CFC.sqrt_mul_sqrt_self _ hρ.nonneg,
    CFC.abs_of_nonneg _ hρ.nonneg, ht]
  norm_num

/-- The common state's purity determines the quadratic statistic for two identical signals. -/
theorem identical_statistic (ρ : Matrix D D ℂ) :
    statistic (fairPair ρ) = (ρ * ρ).trace.re / 4 := by
  rw [statistic_eq_unordered]
  simp only [Fin.sum_univ_two, lt_self_iff_false, Fin.zero_lt_one, not_lt_of_ge (Fin.zero_le 1),
    ite_true, ite_false, zero_add, add_zero, overlap, fairPair, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  ring

/-- Every decoding of a finite measurement on two equally likely identical states errs half
the time. In particular their common optimal error is one half. -/
theorem identical_optimal_error [DecidableEq D] (ρ : Matrix D D ℂ) (ht : ρ.trace = 1) :
    optimalError (fairPair ρ) = 1 / 2 := by
  have tr : ((1 / 2 : ℝ) • ρ).trace.re = 1 / 2 := by simp [Matrix.trace_smul, ht]
  have he : errors (fairPair ρ) = {1 / 2} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨k, M, g, hM, rfl⟩
      change 1 - (∑ y, (M y * ((1 / 2 : ℝ) • ρ)).trace.re) = 1 / 2
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hM.2, Matrix.one_mul, tr]
      norm_num
    · apply Set.singleton_subset_iff.mpr
      have h := constant_guess_mem (fairPair ρ) 0
      simpa only [fairPair, tr, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using h
  rw [optimalError, he, csInf_singleton]

/-- For any normalized pure signal, the quadratic inverse gives `1/2` and Montanaro gives `1/4`. -/
theorem identical_pure_comparison (v : D → ℂ) (hv : star v ⬝ᵥ v = 1) :
    let ρ := vecMulVec v (star v)
    inverse 0 (statistic (fairPair ρ)) = 1 / 2 ∧ binaryMontanaro (1 / 2) ρ ρ = 1 / 4 := by
  let ρ := vecMulVec v (star v)
  have ht : ρ.trace = 1 := by rw [Matrix.trace_vecMulVec, dotProduct_comm, hv]
  have hs : ρ * ρ = ρ := by simp only [ρ, vecMulVec_mul_vecMulVec, hv, one_smul]
  change inverse 0 (statistic (fairPair ρ)) = _ ∧ binaryMontanaro _ ρ ρ = _
  rw [identical_statistic, hs, ht, binaryMontanaro,
    self_fidelity ρ (Matrix.posSemidef_vecMulVec_self_star v) ht]
  norm_num [inverse, radius]

/-- The density matrix of the maximally mixed qubit in the computational basis. -/
@[expose] def mixedQubit : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • 1

private theorem mixedQubit_trace : mixedQubit.trace = 1 := by
  norm_num [mixedQubit, Matrix.trace_smul, Complex.real_smul]

/-- For a common maximally mixed qubit the quadratic inverse is `(1-1/√2)/2`. -/
theorem identical_mixed_qubit_comparison :
    inverse 0 (statistic (fairPair mixedQubit)) = (1 - 1 / Real.sqrt 2) / 2 ∧
    binaryMontanaro (1 / 2) mixedQubit mixedQubit = 1 / 4 := by
  have hp : mixedQubit.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [identical_statistic, binaryMontanaro, self_fidelity _ hp mixedQubit_trace]
  norm_num [mixedQubit, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, inverse, radius]
  ring

/-- The pure and maximally mixed examples give the two opposite strict orderings in Section 6.1. -/
theorem opposite_orderings (v : D → ℂ) (hv : star v ⬝ᵥ v = 1) :
    let ρ := vecMulVec v (star v)
    binaryMontanaro (1 / 2) ρ ρ < inverse 0 (statistic (fairPair ρ)) ∧
    inverse 0 (statistic (fairPair mixedQubit)) <
      binaryMontanaro (1 / 2) mixedQubit mixedQubit := by
  obtain ⟨hq, hf⟩ := identical_pure_comparison v hv
  obtain ⟨hq', hf'⟩ := identical_mixed_qubit_comparison
  dsimp only
  rw [hq, hf, hq', hf']
  refine ⟨by norm_num, ?_⟩
  have h : 1 / 2 < 1 / Real.sqrt 2 := by
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

end Papers.arxiv_2611_30220.Fidelity
