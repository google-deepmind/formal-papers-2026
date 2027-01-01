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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqNorming

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Trace norm of a density integrated over arbitrary measurable partitions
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

open QuantumLearning.Block.Lower (trace_dual trace_dual_bound traceNorm_continuous traceNorm_nonneg
  traceNorm_le_op)
variable {ε : ℝ} {f : Ω → Mat I}
variable {μ : Measure Ω} {P Q : State Ω I}

theorem Split.integral_sum (B : Split Ω J) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∑ i, ∫ ω in B.cell i, g ω ∂μ = ∫ ω, g ω ∂μ := by
  rw [← integral_iUnion_fintype B.cell_measurable B.disjoint
    (fun _ => hg.integrableOn),B.cover,setIntegral_univ]

theorem integrable_norm (hf : Integrable f μ) : Integrable (fun ω => traceNorm (f ω)) μ :=
  (hf.norm.const_mul (Fintype.card I : ℝ)).mono'
    (traceNorm_continuous.comp_aestronglyMeasurable hf.1)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (traceNorm_nonneg _)]
      exact traceNorm_le_op _)

theorem norm_integral (hf : Integrable f μ) :
    traceNorm (∫ ω, f ω ∂μ) ≤ ∫ ω, traceNorm (f ω) ∂μ := by
  obtain ⟨K,hK,h⟩ := trace_dual (∫ ω, f ω ∂μ)
  rw [← h]
  change pairL K (∫ ω, f ω ∂μ) ≤ _
  rw [← (pairL K).integral_comp_comm hf]
  exact integral_mono ((pairL K).integrable_comp hf) (integrable_norm hf)
    (fun _ => trace_dual_bound _ hK)

theorem partition_upper (B : Split Ω J) (hf : Integrable f μ) :
    ∑ i, traceNorm (∫ ω in B.cell i, f ω ∂μ) ≤ ∫ ω, traceNorm (f ω) ∂μ := by
  rw [← B.integral_sum (integrable_norm hf)]
  exact sum_le_sum fun _ _ => norm_integral hf.integrableOn

theorem partition_lower (hε : 0 < ε) (hf : Integrable f μ) (hm : StronglyMeasurable f) :
    ∃ (J : Type) (_ : Fintype J) (B : Split Ω J),
      (1-ε) * (∫ ω, traceNorm (f ω) ∂μ) ≤ ∑ i, traceNorm (∫ ω in B.cell i, f ω ∂μ) := by
  obtain ⟨J,hJ,hn,K,hK,h⟩ := norming I hε
  obtain ⟨B,hB⟩ := choose_cells
    (fun j ω => (1-ε) * traceNorm (f ω) ≤ pairL (K j) (f ω))
    (fun j => measurableSet_le
      (measurable_const.mul (traceNorm_continuous.comp_stronglyMeasurable hm).measurable)
      ((pairL _).continuous.comp_stronglyMeasurable hm).measurable)
    (fun ω => h (f ω))
  refine ⟨J,hJ,B,?_⟩
  rw [← B.integral_sum (integrable_norm hf),mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (trace_dual_bound _ (hK i))
  change _ ≤ pairL (K i) _
  rw [← (pairL (K i)).integral_comp_comm hf.integrableOn,← integral_const_mul]
  exact setIntegral_mono_on ((integrable_norm hf).const_mul _).integrableOn
    ((pairL (K i)).integrable_comp hf).integrableOn (B.cell_measurable i) (hB i)


end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
