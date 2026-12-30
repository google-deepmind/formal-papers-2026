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

public import Papers.quantum_learning_and_measurement.LearnBridgeSeqLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Countable additivity of the limiting event functional
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace QuantumLearning.Calibration.Subsequence

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {X : Type*} {μ : X → Measure Ω} {z : ℕ → X}

namespace Variation

variable {f : ℕ → Set Ω} (h : Variation z μ)
  (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f))

open scoped Classical in
/-- `cut` is given by `⋃ i ∈ L, f i`. -/
def cut (f : ℕ → Set Ω) (L : Finset ℕ) := ⋃ i ∈ L, f i

include hf in
open scoped Classical in
theorem cut_measurable (L : Finset ℕ) : MeasurableSet (cut f L) :=
  MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hf i))

include hd hf in
open scoped Classical in
theorem union_limit (ν : Measure Ω) [IsFiniteMeasure ν] :
    Tendsto (fun L => ν.real (cut f L)) atTop (𝓝 (ν.real (⋃ i, f i))) := by
  have hh : HasSum (fun i => ν (f i)) (ν (⋃ i, f i)) := by
    rw [measure_iUnion hd hf]
    exact CompleteLattice.summable.hasSum
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hh
  refine ht.congr (fun L => ?_)
  change (∑ i ∈ L, ν (f i)).toReal = _
  rw [Measure.real,cut,measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hf i)]

include h hf hd
variable [∀ x, IsFiniteMeasure (μ x)]

open scoped Classical in
theorem finite_sum (L : Finset ℕ) : value z μ (cut f L) = ∑ i ∈ L, value z μ (f i) := by
  refine tendsto_nhds_unique (h.tends (cut_measurable hf L)) ?_
  refine (tendsto_finsetSum (f := fun i n => (μ (z n)).real (f i)) L
    (fun i _ => h.tends (hf i))).congr (fun n => ?_)
  rw [cut,measureReal_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hf i)]

open scoped Classical in
theorem additive : HasSum (fun i => value z μ (f i)) (value z μ (⋃ i, f i)) := by
  have ht := h.transfer (cut_measurable hf) (MeasurableSet.iUnion hf)
    (l := atTop) (fun n => union_limit hf hd (μ (z n)))
  exact ht.congr ((h.finite_sum hf hd))


end Variation

end QuantumLearning.Calibration.Subsequence
end

end Papers.quantum_learning_and_measurement
