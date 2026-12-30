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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqRelease

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A measurement channel with its answer encoded as a diagonal matrix
-/

open MeasureTheory Finset Filter
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control
namespace Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL pair_sub pair_sub_left traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
open Density (Ix chart density)
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open Matrix
namespace Register
variable [DecidableEq J]

/-- `row` is given by `Matrix.single j i (1:ℂ) * CFC.sqrt A`. -/
def row (A : Mat I) (j : J) (i : I) : Matrix J I ℂ := Matrix.single j i (1:ℂ) * CFC.sqrt A

open scoped Classical in
theorem root {I : Type} [Fintype I] (A : Mat I) :
    (CFC.sqrt A)ᴴ = CFC.sqrt A := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

theorem complete {A : Mat I} (ha : 0 ≤ A) (j : J) :
    ∑ i, (row A j i)ᴴ * row A j i = A := by
  have h (i : I) : (row A j i)ᴴ * row A j i =
      CFC.sqrt A * Matrix.single i i (1:ℂ) * CFC.sqrt A := by
    rw [row,conjTranspose_mul,conjTranspose_single,star_one,root,
      ← Matrix.mul_assoc,Matrix.mul_assoc (CFC.sqrt A),single_mul_single_same,one_mul]
  simp_rw [h]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,sum_single_one,Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self A ha]

omit [Fintype J] in
theorem read_diag (A : Mat I) (j : J) (i : I) :
    (Matrix.single j i (1:ℂ) * A * Matrix.single i j (1:ℂ) : Mat J) = Matrix.single j j (A i i) :=
        by
  apply Matrix.ext
  intro x y
  by_cases hy : y = j
  · subst y
    rw [mul_single_apply_same,mul_one]
    by_cases hx : x = j
    · subst x
      rw [single_mul_apply_same,one_mul,Matrix.single_apply_same]
    rw [single_mul_apply_of_ne _ _ _ _ _ hx]
    simp [Ne.symm hx]
  rw [mul_single_apply_of_ne _ _ _ _ _ hy]
  simp [Ne.symm hy]

omit [Fintype J] in
theorem transfer {A : Mat I} (ha : 0 ≤ A) (X : Mat I) (j : J) :
    ∑ i, row A j i * X * (row A j i)ᴴ = Matrix.single j j (Matrix.trace (A*X)) := by
  have hh (i) : row A j i * X * (row A j i)ᴴ =
      Matrix.single j j ((CFC.sqrt A * X * CFC.sqrt A) i i) := by
    rw [row,conjTranspose_mul,conjTranspose_single,star_one,root,← read_diag]
    simp only [Matrix.mul_assoc]
  simp_rw [hh]
  have ht : Matrix.trace (CFC.sqrt A * X * CFC.sqrt A) = Matrix.trace (A*X) := by
    rw [trace_mul_comm,← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self A ha]
  rw [← ht]
  apply Matrix.ext
  intro x y
  simp [Matrix.sum_apply,Matrix.single_apply,Matrix.trace]


end Register
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
