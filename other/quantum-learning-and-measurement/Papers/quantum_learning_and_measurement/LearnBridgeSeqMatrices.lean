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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqQuantum
public import Papers.quantum_learning_and_measurement.LearnBridgeCqDefinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform limits of the finite output matrices for all measurable events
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
/-- `matrix` is given by `limUnder atTop (fun n => (Q (z n)).op s)`. -/
def matrix (z : ℕ → X) (Q : X → State Ω I) (s : Set Ω) :=
  limUnder atTop (fun n => (Q (z n)).op s)

include h ht

open scoped Classical in
theorem tail (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ s : Set Ω, MeasurableSet s →
      dist ((Q (z n)).op s) ((Q (z m)).op s) < ε := by
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  refine ⟨N,fun n hn m hm s hs => ?_⟩
  let W := (Q (z n)).op s - (Q (z m)).op s
  have hp : ‖W‖ ≤ traceNorm W := CFC.norm_abs.symm.trans_le (norm_le_trace (CFC.abs_nonneg W))
  have h₁ : traceNorm W / 2 < ε/2 :=
    (event_le _ _ ((ht _).trans (ht _).symm) hs).trans_lt (hN n hn m hm)
  rw [dist_eq_norm]
  exact hp.trans_lt (by linarith)

open scoped Classical in
theorem tends (hs : MeasurableSet s) :
    Tendsto (fun n => (Q (z n)).op s) atTop (𝓝 (matrix z Q s)) := by
  have hc : CauchySeq (fun n => (Q (z n)).op s) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := h.tail ht ε he
    exact ⟨N,fun i hi j hj => hN i hi j hj s hs⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rw [matrix,hx.limUnder_eq]
  exact hx

open scoped Classical in
theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set Ω, MeasurableSet s →
      dist ((Q (z n)).op s) (matrix z Q s) < ε := by
  obtain ⟨N,hN⟩ := h.tail ht (ε/2) (half_pos he)
  refine ⟨N,fun n hn s hs => lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine le_of_tendsto ((tendsto_const_nhds (x := (Q (z n)).op s)).dist (h.tends ht hs)) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN n hn m hm s hs).le


end Half

end Subsequence
end QuantumLearning.Control.Cq
end

end Papers.quantum_learning_and_measurement
