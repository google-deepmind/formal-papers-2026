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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredBranch

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
variable [DecidableEq α] [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {good : ι → Prop} {G : ι → Ω → E → ℝ}
/-- Fields of `Distribution` for the companion construction: `pos`, `total`. -/
structure Distribution (X : E → Mat α) (P : Ω → E → ℝ) : Prop where
  /-- `Distribution.pos` has type `∀ y x, 0 ≤ P y x`. -/
  pos : ∀ y x, 0 ≤ P y x
  /-- `Distribution.total` has type `∀ x, ∑ y, P y x = (X x).trace.re`. -/
  total : ∀ x, ∑ y, P y x = (X x).trace.re

omit [DecidableEq α] in
theorem Distribution.dom (h : Distribution X P) (y : Ω) (x : E) :
    ‖P y x‖ ≤ (X x).trace.re := by
  rw [Real.norm_of_nonneg (h.pos y x),← h.total]
  exact single_le_sum (f:=fun z => P z x) (fun z _ => h.pos z x) (mem_univ y)

omit [IsFiniteMeasure μ] in
theorem Normalized.envelope (hn : Normalized μ C)
    (hg : ∀ᵐ i ∂μ, good i) (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
    (h : ∀ i, good i → Distribution ((C i).push ∘ X) (G i)) (y : Ω) (x : E) :
    Integrable (fun i => G i y x) μ := by
  refine ((pairMap (X x)).toContinuousLinearMap.integrable_comp hn.integrable).mono'
    (hm y x) ?_
  filter_upwards [hg] with i hi
  change ‖G i y x‖ ≤ rp (X x) ((C i).pull 1)
  rw [rp_comm,rp,← (C i).trace_push]
  exact (h i hi).dom y x

theorem select {R : Family Ω E} (hc : Closed R) (hr : Scalable R)
    (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
    (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
    (hw : W.FG) (hs : ∀ i, good i → ∀ y, G i y ∈ W)
    (h : ∀ i, good i → Distribution ((C i).push ∘ X) (G i))
    (hr' : ∀ i, good i → R ((C i).push ∘ X) (G i)) :
    R X (Aggregate μ G) :=
  compactify hc hr hn hg (hn.envelope hg hm h) hw hs hr'

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
