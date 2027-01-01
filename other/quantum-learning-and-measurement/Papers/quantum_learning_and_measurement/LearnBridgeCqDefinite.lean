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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqTriangle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separation of states by the joint output metric
-/

open MeasureTheory Finset
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace QuantumLearning.Control.Cq
open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (traceNorm traceNorm_nonneg)
variable {Ω : Type} [MeasurableSpace Ω] {I : Type} [Fintype I] [DecidableEq I]

theorem definite {A : Mat I} (h : traceNorm A ≤ 0) : A = 0 := by
  have hp := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)
  have he : (CFC.abs A).trace = 0 := by
    rw [← Block.State.pos_value hp.trace_nonneg]
    exact (congrArg Complex.ofReal (le_antisymm h (traceNorm_nonneg A))).trans Complex.ofReal_zero
  have hz := hp.trace_eq_zero_iff.mp he
  rw [← star_mul_self_eq_zero,← CFC.abs_mul_abs,hz,zero_mul]

theorem event_le (P Q : State Ω I) (he : P.total = Q.total)
    {s : Set Ω} (hs : MeasurableSet s) :
    traceNorm (P.op s - Q.op s) / 2 ≤ half P Q := by
  classical
  let B : Split Ω Bool := ⟨fun ω => decide (ω ∈ s),by
    intro b
    cases b
    · simp only [decide_eq_false_iff_not]; exact hs.compl
    simpa using hs⟩
  have h := B.le_half P Q he
  have ht : B.cell true = s := by ext x; simp [Split.cell,B]
  rw [Split.variation,Fintype.sum_bool,ht] at h
  exact le_trans (le_add_of_nonneg_right (div_nonneg (traceNorm_nonneg _) zero_le_two)) h

theorem half_zero_iff (P Q : State Ω I) (he : P.total = Q.total) :
    half P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have ho : P.op = Q.op := by
      refine VectorMeasure.ext fun s hs => sub_eq_zero.mp (definite ?_)
      have ht := (event_le P Q he hs).trans_eq h
      linarith
    cases P
    cases Q
    congr
  rintro rfl
  refine le_antisymm (half_le _ _ rfl le_rfl ?_) (nonneg _ _ rfl)
  intro J hJ D
  simp


end QuantumLearning.Control.Cq
end

end Papers.quantum_learning_and_measurement
