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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqMatrixLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completeness in the integrated trace metric for normalized output states
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Cq
namespace Subsequence
open Calibration.Subsequence
open Probe (Op)
open Readout (Detector reduced)
open Setting (send)

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {X : Type*} {z : ℕ → X} {Q : X → State Ω I} {ν : Measure Y}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

open QuantumLearning.Block (Mat)
open QuantumLearning.Block.Lower (pairL traceNorm)
open QuantumLearning.Block.Learn (norm_le_trace)
namespace Half
variable {s : Set Ω} (h : Half z Q) (ht : ∀ x, (Q x).total = 1)

open scoped Classical in
theorem total : (h.limit ht).total = 1 := by
  rw [State.total,State.weight_pair]
  refine tendsto_nhds_unique
    ((pairL 1).continuous.continuousAt.tendsto.comp (h.tends ht MeasurableSet.univ)) ?_
  exact tendsto_const_nhds.congr fun n => ((ht (z n)).symm.trans (State.weight_pair _ _))

open scoped Classical in
theorem scores (D : Test Ω I J) :
    Tendsto (fun n => D.value (Q (z n))) atTop (𝓝 (D.value (h.limit ht))) := by
  unfold Test.value
  exact tendsto_finsetSum _ fun j _ =>
    (pairL (D.ask j)).continuous.continuousAt.tendsto.comp
      (h.tends ht (D.split.cell_measurable j))

open scoped Classical in
theorem convergence :
    Tendsto (fun n => half (Q (z n)) (h.limit ht)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  have heq := (ht (z n)).trans (h.total ht).symm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Cq.nonneg _ _ heq)]
  refine lt_of_le_of_lt (half_le _ _ heq (half_pos he).le ?_) (half_lt_self he)
  intro J fJ D
  refine le_of_tendsto ((tendsto_const_nhds (x := D.value (Q (z n)))).sub
    (h.scores ht D)).abs ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (D.le_half _ _ ((ht _).trans (ht _).symm)).trans (hN n hn m hm).le


end Half

end Subsequence
end QuantumLearning.Control.Cq
end

end Papers.quantum_learning_and_measurement
