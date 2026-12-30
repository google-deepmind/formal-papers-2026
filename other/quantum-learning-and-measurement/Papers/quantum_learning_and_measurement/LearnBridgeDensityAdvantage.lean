/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeDensityPositive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-sided advantage for unnormalized Hermitian output differences
-/

open MeasureTheory Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Density
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower
open Probe (Op expect)
open Readout (sendL send_one send_adjoint effect reduced)
open Setting (send)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (v : Joint E H) (w : Joint F H)

variable {I : Type*} [Fintype I] [DecidableEq I] {X Y A : Mat I}

/-- `advantage` is given by `(traceNorm X + X.trace.re) / 2`. -/
def advantage (X : Mat I) := (traceNorm X + X.trace.re) / 2

theorem pair_one (X : Mat I) : Block.Lower.pair 1 X = X.trace.re := by
  rw [Block.Lower.pair,one_mul]

theorem advantage_le (hx : IsSelfAdjoint X) (ha : 0 ≤ A) (hu : A ≤ 1) :
    Block.Lower.pair A X ≤ advantage X := by
  have h := binary_bound hx ha (sub_nonneg.mpr hu) (add_sub_cancel _ _)
  rw [pair_sub_left,pair_one] at h
  unfold advantage
  linarith only [h,le_abs_self (Block.Lower.pair A X),
    neg_le_abs (X.trace.re-Block.Lower.pair A X)]

theorem advantage_nonneg (hx : IsSelfAdjoint X) : 0 ≤ advantage X := by
  simpa [Block.Lower.pair] using advantage_le hx (A := 0) le_rfl zero_le_one

theorem advantage_attained (hx : IsSelfAdjoint X) :
    ∃ A, IsStarProjection A ∧ Block.Lower.pair A X = advantage X := by
  obtain ⟨A,ha,ht⟩ := helstrom hx
  rw [pair_sub_left,pair_one] at ht
  rcases le_total 0 (Block.Lower.pair A X) with h|h <;>
    rcases le_total 0 (X.trace.re - Block.Lower.pair A X) with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k] at ht
    refine ⟨1,IsStarProjection.one _,?_⟩
    rw [pair_one,advantage]
    linarith only [ht]
  · rw [abs_of_nonneg h,abs_of_nonpos k] at ht
    exact ⟨A,ha,by unfold advantage; linarith only [ht]⟩
  · rw [abs_of_nonpos h,abs_of_nonneg k] at ht
    refine ⟨1-A,ha.one_sub,?_⟩
    rw [pair_sub_left,pair_one,advantage]
    linarith only [ht]
  · rw [abs_of_nonpos h,abs_of_nonpos k] at ht
    refine ⟨0,IsStarProjection.zero _,?_⟩
    rw [Block.Lower.pair,zero_mul,Matrix.trace_zero,Complex.zero_re,advantage]
    linarith only [ht]


end Density
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
