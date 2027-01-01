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

public import Papers.quantum_learning_and_measurement.LearnBridgeCqIntegrals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality with the integrated half trace distance for arbitrary output versions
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

theorem scalar_limit {x y : ℝ} (h : ∀ ε : ℝ, 0 < ε → (1-ε)*x ≤ y) : x ≤ y := by
  have hn := nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi (0:ℝ))
  have ht : Tendsto (fun ε : ℝ => (1-ε)*x) (𝓝[>] (0:ℝ)) (𝓝 ((1-0)*x)) :=
    ((tendsto_const_nhds.sub (tendsto_id.mono_left hn)).mul tendsto_const_nhds)
  simpa only [sub_zero,one_mul] using le_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

theorem variation_formula (D : Version P μ) (R : Version Q μ) (B : Split Ω J) :
    B.variation P Q =
      (∑ j, traceNorm (∫ ω in B.cell j, D.rho ω - R.rho ω ∂μ)) / 2 := by
  rw [Split.variation,← sum_div]
  refine congrArg (fun x : ℝ => x/2) ?_
  exact sum_congr rfl fun j _ => by
    rw [integral_sub D.integrable.integrableOn R.integrable.integrableOn,
      D.recover _ (B.cell_measurable j),R.recover _ (B.cell_measurable j)]

theorem half_formula (he : P.total = Q.total) (D : Version P μ) (R : Version Q μ) :
    half P Q = (∫ ω, traceNorm (D.rho ω - R.rho ω) ∂μ) / 2 := by
  have hi := D.integrable.sub R.integrable
  apply le_antisymm
  · refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨J,hJ,B,rfl⟩)
    · exact div_nonneg (integral_nonneg fun _ => traceNorm_nonneg _) (by norm_num)
    rw [variation_formula D R]
    exact div_le_div_of_nonneg_right (partition_upper B hi) (by norm_num)
  refine scalar_limit fun ε hε => ?_
  obtain ⟨J,hJ,B,h⟩ := partition_lower hε hi (D.strong.sub R.strong)
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans
    ((variation_formula D R B).symm.trans_le (B.le_half P Q he))

theorem half_integral (he : P.total = Q.total) : ∃ D : Version P (P.law + Q.law),
    ∃ R : Version Q (P.law + Q.law),
      half P Q = (∫ ω, traceNorm (D.rho ω - R.rho ω) ∂(P.law + Q.law)) / 2 := by
  obtain ⟨⟨D⟩,⟨R⟩⟩ := common P Q
  exact ⟨D,R,half_formula he D R⟩


end Cq
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
