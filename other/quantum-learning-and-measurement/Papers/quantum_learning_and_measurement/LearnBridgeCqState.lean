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

public import Papers.quantum_learning_and_measurement.LearnBridgeDensityOutput
public import Papers.quantum_learning_and_measurement.LearnBridgeStrongRadon
public import Papers.quantum_learning_and_measurement.LearnBridgeGaussian

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A classical outcome space with a finite quantum register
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
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {s : Set Ω} {ν : Measure Y}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Fields of `State` for A classical outcome space with a finite quantum register: `op`,
`positive`. -/
structure State (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I] where
  /-- `State.op` has type `VectorMeasure Ω (Mat I)`. -/
  op : VectorMeasure Ω (Mat I)
  /-- `State.positive` has type `∀ s, MeasurableSet s → 0 ≤ op s`. -/
  positive : ∀ s, MeasurableSet s → 0 ≤ op s

namespace State
variable (P : State Ω I)

/-- `weight` is given by `(P.op s).trace.re`. -/
def weight (s : Set Ω) := (P.op s).trace.re

/-- `total` is given by `P.weight Set.univ`. -/
def total := P.weight Set.univ

theorem bound (hs : MeasurableSet s) : ‖P.op s‖ ≤ P.weight s :=
  norm_le_trace (P.positive s hs)

theorem weight_pos (hs : MeasurableSet s) : 0 ≤ P.weight s :=
  (norm_nonneg _).trans (P.bound hs)

theorem weight_pair (s : Set Ω) : P.weight s = pairL 1 (P.op s) :=
  (Density.pair_one _).symm

theorem add {f : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Function.onFun Disjoint f)) :
    HasSum (fun i => P.weight (f i)) (P.weight (⋃ i, f i)) := by
  simp_rw [weight_pair]
  exact (P.op.m_iUnion hm hd).mapL (pairL 1)

/-- `law` in A classical outcome space with a finite quantum register. -/
def law : Measure Ω :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (P.weight s))
    (by rw [weight,P.op.empty,Matrix.trace_zero,Complex.zero_re,ENNReal.ofReal_zero])
    (by
      intro f hm hd
      have h := P.add hm hd
      rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => P.weight_pos (hm i)) h.summable])

theorem law_apply (hs : MeasurableSet s) : P.law s = ENNReal.ofReal (P.weight s) :=
  Measure.ofMeasurable_apply _ hs

instance : IsFiniteMeasure P.law where
  measure_univ_lt_top := by rw [law_apply _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

theorem real (hs : MeasurableSet s) : P.law.real s = P.weight s := by
  rw [Measure.real,law_apply _ hs,ENNReal.toReal_ofReal (P.weight_pos hs)]

theorem weight_bound (hs : MeasurableSet s) : P.weight s ≤ P.total := by
  rw [total,← P.real hs,← P.real MeasurableSet.univ]
  exact measureReal_mono (Set.subset_univ s)

theorem absolutely (hs : MeasurableSet s) (hz : P.law s = 0) : P.op s = 0 := by
  have h := P.bound hs
  rw [← P.real hs,Measure.real,hz,ENNReal.toReal_zero] at h
  exact norm_le_zero_iff.mp h

/-- `point` has type `State Ω I` in A classical outcome space with a finite quantum register. -/
def point (ω : Ω) (A : Mat I) (ha : 0 ≤ A) : State Ω I where
  op := VectorMeasure.dirac ω A
  positive s hs := by
    by_cases h : ω ∈ s
    · rwa [VectorMeasure.dirac_apply_of_mem hs h]
    rw [VectorMeasure.dirac_apply_of_notMem h]

theorem point_total (ω : Ω) (A : Mat I) (ha : 0 ≤ A) :
    (point ω A ha).total = A.trace.re := by
  rw [total,weight,point]
  rw [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ ω)]


end State
end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
