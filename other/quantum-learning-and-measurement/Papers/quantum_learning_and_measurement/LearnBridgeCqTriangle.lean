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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqTrace

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetry and triangle inequality for the full output distance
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

variable (P Q R : State Ω I)

theorem half_symm (h : P.total = Q.total) : half P Q = half Q P := by
  apply le_antisymm
  · refine half_le _ _ h (nonneg _ _ h.symm) fun J hJ D => ?_
    rw [abs_sub_comm]
    exact D.le_half _ _ h.symm
  refine half_le _ _ h.symm (nonneg _ _ h) fun J hJ D => ?_
  rw [abs_sub_comm]
  exact D.le_half _ _ h

theorem half_triangle (hp : P.total = Q.total) (hq : Q.total = R.total) :
    half P R ≤ half P Q + half Q R := by
  refine half_le _ _ (hp.trans hq) (add_nonneg (nonneg _ _ hp) (nonneg _ _ hq))
    fun J hJ D => ?_
  exact (abs_sub_le _ (D.value Q) _).trans (add_le_add (D.le_half _ _ hp) (D.le_half _ _ hq))


end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
